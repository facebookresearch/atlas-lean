/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameSearch

/-!
# Run a checked row test for each position of a physical word

The row test sees both a binary and a unary position counter. It must restore
its input store before returning. Only after a successful row does this loop
consume a fuel bit and increment both counters.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Advance a binary counter and extend the physical index by one bit.**

Source: derived here. -/
noncomputable def advanceCounter (k : Fin 4 ↪ K) : Program K Bool :=
  bind (pop (k 0)) fun _ =>
    bind (bump (k 1) (k 3)) fun _ =>
      bind (pushWord (k 2) [true]) fun _ => pure true

/-- **Check and advance one row if physical fuel remains.** A false row test fails.

Source: derived here. -/
noncomputable def counterStep (k : Fin 4 ↪ K) (test : Program K Bool) : Program K Bool :=
  bind (hasWord (k 0)) fun more =>
    if more then bind test (fun yes => if yes then advanceCounter k else fail)
    else pure false

/-- **Check every row from a base index with one unit of physical fuel per row.**

Source: derived here. -/
noncomputable def testCounter (k : Fin 4 ↪ K) (test : Program K Bool) : Program K Unit :=
  iterate (counterStep k test)

/-- **The loop store after advancing by the indicated number of rows.**

Source: derived here. -/
def counterStore (k : Fin 4 ↪ K) (S : Store K) (base rows : ℕ) : Store K :=
  update (setTwo S (k 0) (k 1) ((S (k 0)).drop rows) (encodeNat (base + rows)))
    (k 2) (List.replicate rows true ++ S (k 2))

private theorem counter_store_zero (k : Fin 4 ↪ K) (S : Store K) (base : ℕ)
    (hc : S (k 1) = encodeNat base) : counterStore k S base 0 = S := by
  have h0 : update S (k 0) (S (k 0)) = S := update_eq_self _ _
  have h1 : update S (k 1) (encodeNat base) = S := by rw [← hc, update_eq_self]
  simp only [counterStore, Nat.add_zero, List.drop_zero, List.replicate_zero, List.nil_append,
    setTwo, h0, h1, update_eq_self]

private theorem counter_store_next (k : Fin 4 ↪ K) (S : Store K) (base rows : ℕ) :
    counterStore k (counterStore k S base 1) (base + 1) rows =
      counterStore k S base (rows + 1) := by
  let T := counterStore k S base 1
  have h01 : k 0 ≠ k 1 := k.injective.ne (by decide)
  have h02 : k 0 ≠ k 2 := k.injective.ne (by decide)
  have hT0 : T (k 0) = (S (k 0)).drop 1 := by
    simp only [T, counterStore, setTwo, update_of_ne h02, update_of_ne h01, update_self]
  have hT2 : T (k 2) = List.replicate 1 true ++ S (k 2) := by
    simp only [T, counterStore, update_self]
  unfold counterStore
  change update (setTwo T (k 0) (k 1) ((T (k 0)).drop rows) (encodeNat (base + 1 + rows)))
      (k 2) (List.replicate rows true ++ T (k 2)) = _
  rw [hT0, hT2, List.drop_drop, ← List.append_assoc, ← List.replicate_add]
  have ha : base + 1 + rows = base + (rows + 1) := by omega
  have hb : 1 + rows = rows + 1 := by omega
  rw [ha, hb]
  funext i
  by_cases h2 : i = k 2
  · subst i
    simp only [update_self]
  by_cases h1 : i = k 1
  · subst i
    simp only [setTwo, update_of_ne h2, update_self]
  by_cases h0 : i = k 0
  · subst i
    simp only [setTwo, update_of_ne h2, update_of_ne h1, update_self]
  simp only [T, counterStore, setTwo, update_of_ne h0, update_of_ne h1, update_of_ne h2]

private theorem advanceCounter_run (k : Fin 4 ↪ K) (S : Store K) (base : ℕ)
    (hc : S (k 1) = encodeNat base) (ht : S (k 3) = []) :
    Works (advanceCounter k) (2 * (S (k 1)).length + 5) S
      (some (true, counterStore k S base 1)) := by
  let f := k 0
  let c := k 1
  let u := k 2
  let t := k 3
  let A := update S f (S f).tail
  let T := setTwo S f c (S f).tail (encodeNat (base + 1))
  let U := update T u (true :: S u)
  let B := bind (bump c t) fun _ => bind (pushWord u [true]) fun _ => pure true
  have hp : Works (pop f) 1 S (some ((S f).head?, A)) := pop_run f S
  have hAc : A c = S c := update_of_ne (k.injective.ne (by decide : (1 : Fin 4) ≠ 0)) _ _
  have hAt : A t = [] :=
    (update_of_ne (k.injective.ne (by decide : (3 : Fin 4) ≠ 0)) _ _).trans ht
  have hb := bump_run c t (k.injective.ne (by decide)) A hAt
  have hb' : Works (bump c t) (2 * (S c).length + 2) A (some ((), T)) := by
    simpa only [hAc, show S c = encodeNat base from hc, BinarySucc.incBits_encodeNat, T, A,
      setTwo] using hb
  have hTu : T u = S u := by
    have huc : u ≠ c := k.injective.ne (by decide)
    have huf : u ≠ f := k.injective.ne (by decide)
    simp only [T, setTwo, update_of_ne huc, update_of_ne huf]
  have hu : Works (pushWord u [true]) 1 T (some ((), U)) := by
    simpa only [hTu, List.cons_append, List.nil_append] using pushWord_run u [true] T
  have h := bind_some (q := fun _ : Option Bool => B) hp
    (bind_some (q := fun _ : Unit => bind (pushWord u [true]) fun _ => pure true) hb'
      (bind_some (q := fun _ : Unit => pure true) hu (pure_run true U)))
  have hU : U = counterStore k S base 1 := by
    have hd : (S f).tail = (S f).drop 1 := by cases S f <;> rfl
    simp only [U, T, counterStore, f, c, u, show (S (k 0)).tail = (S (k 0)).drop 1 from hd]
    rfl
  rw [hU] at h
  change Works (bind (pop f) (fun _ => B)) (2 * (S c).length + 5) S _
  exact h.mono (by omega)

private theorem counterStep_run (k : Fin 4 ↪ K) (test : Program K Bool) (S : Store K)
    (base cost : ℕ) (answer : Bool) (hc : S (k 1) = encodeNat base) (ht : S (k 3) = [])
    (hr : (S (k 0)) ≠ [] → Works test cost S (some (answer, S))) :
    Works (counterStep k test) (cost + 2 * (S (k 1)).length + 6) S
      (if S (k 0) = [] then some (false, S) else
        if answer then some (true, counterStore k S base 1) else none) := by
  let f := k 0
  let d (yes : Bool) := if yes then advanceCounter k else fail
  let cont (more : Bool) := if more then bind test d else pure false
  have hhead := hasWord_run f S
  change Works (bind (hasWord f) cont) _ S _
  by_cases he : S f = []
  · have hf : Works (hasWord f) 1 S (some (false, S)) := by simpa [he] using hhead
    have h := bind_some (q := cont) hf (pure_run false S)
    have hB : 1 + 1 ≤ cost + 2 * (S (k 1)).length + 6 := by omega
    simpa only [show S (k 0) = [] from he, ite_true] using h.mono hB
  · have hf : Works (hasWord f) 1 S (some (true, S)) := by cases h : S f <;> simp_all
    cases answer with
    | false =>
      have h := bind_some (q := cont) hf (bind_some (q := d) (hr he) (fail_run S))
      have hB : 1 + (cost + 1) ≤ cost + 2 * (S (k 1)).length + 6 := by omega
      simpa only [ite_eq_right (show S (k 0) ≠ [] from he), Bool.false_eq_true, ite_false] using
        h.mono hB
    | true =>
      have h := bind_some (q := cont) hf
        (bind_some (q := d) (hr he) (advanceCounter_run k S base hc ht))
      have hB : 1 + (cost + (2 * (S (k 1)).length + 5)) ≤ cost + 2 * (S (k 1)).length + 6 := by
        omega
      simpa only [ite_eq_right (show S (k 0) ≠ [] from he), ite_true] using h.mono hB


/-- **A row either returns its Boolean result and restores the store, or rejects early.**

Source: derived here. -/
def CounterRowWorks (test : Program K Bool) (cost : ℕ) (S : Store K) (answer : Bool) : Prop :=
  Works test cost S (some (answer, S)) ∨ (answer = false ∧ Works test cost S none)

private theorem counterStep_checked_run (k : Fin 4 ↪ K) (test : Program K Bool) (S : Store K)
    (base cost : ℕ) (answer : Bool) (hc : S (k 1) = encodeNat base) (ht : S (k 3) = [])
    (hr : (S (k 0)) ≠ [] → CounterRowWorks test cost S answer) :
    Works (counterStep k test) (cost + 2 * (S (k 1)).length + 6) S
      (if S (k 0) = [] then some (false, S) else
        if answer then some (true, counterStore k S base 1) else none) := by
  by_cases he : S (k 0) = []
  · exact counterStep_run k test S base cost answer hc ht (fun h => (h he).elim)
  · rcases hr he with h | ⟨ha, hn⟩
    · exact counterStep_run k test S base cost answer hc ht (fun _ => h)
    · subst answer
      let f := k 0
      let d (yes : Bool) := if yes then advanceCounter k else fail
      let cont (more : Bool) := if more then bind test d else pure false
      have hp : Works (hasWord f) 1 S (some (true, S)) := by
        have hp := hasWord_run f S
        have he' : S f ≠ [] := he
        cases hw : S f <;> simp_all
      have h := bind_some (q := cont) hp (bind_none (q := d) hn)
      have hb : 1 + cost ≤ cost + 2 * (S (k 1)).length + 6 := by omega
      simpa only [counterStep, ite_eq_right he, Bool.false_eq_true, ite_false] using h.mono hb

open Classical in
/-- **Compose checked rows with early failure into an actual bounded scan.** Every row that
passes restores its store. Rows that fail can return false or use the failure continuation.

Source: derived here. -/
theorem testCounter_checked_run (k : Fin 4 ↪ K) (test : Program K Bool) (S : Store K)
    (base count room perRow : ℕ) (passes : ℕ → Bool)
    (hcount : (S (k 0)).length = count) (hc : S (k 1) = encodeNat base) (ht : S (k 3) = [])
    (hroom : ∀ i ≤ count, (encodeNat (base + i)).length ≤ room)
    (hrow : ∀ i < count,
      CounterRowWorks test perRow (counterStore k S base i) (passes (base + i))) :
    Works (testCounter k test) ((count + 1) * (perRow + 2 * room + 6)) S
      (if ∀ i < count, passes (base + i) = true then some ((), counterStore k S base count)
        else none) := by
  let C := perRow + 2 * room + 6
  induction count generalizing S base with
  | zero =>
    have h0 : S (k 0) = [] := List.length_eq_zero_iff.mp hcount
    have hb : (S (k 1)).length ≤ room := by
      rw [hc]
      simpa only [Nat.add_zero] using hroom 0 le_rfl
    have hcost : perRow + 2 * (S (k 1)).length + 6 ≤ C := by dsimp only [C]; omega
    have h := (counterStep_run k test S base perRow false hc ht
      (fun h => (h h0).elim)).mono hcost
    have hstep : Works (counterStep k test) C S (some (false, S)) := by
      simpa only [ite_eq_left h0] using h
    have hyes : ∀ i < 0, passes (base + i) = true := fun i hi => (Nat.not_lt_zero i hi).elim
    simpa only [testCounter, Nat.zero_add, Nat.one_mul, ite_eq_left hyes,
      counter_store_zero k S base hc] using repeat_stop hstep
  | succ count ih =>
    have h0 : S (k 0) ≠ [] := by
      intro he
      rw [he, List.length_nil] at hcount
      omega
    have hcz := counter_store_zero k S base hc
    have hbody : CounterRowWorks test perRow S (passes base) := by
      simpa only [hcz, Nat.add_zero] using hrow 0 (Nat.succ_pos _)
    have hb : (S (k 1)).length ≤ room := by
      rw [hc]
      simpa only [Nat.add_zero] using hroom 0 (Nat.zero_le _)
    have hcost : perRow + 2 * (S (k 1)).length + 6 ≤ C := by dsimp only [C]; omega
    have hstep := (counterStep_checked_run k test S base perRow (passes base) hc ht
      (fun _ => hbody)).mono hcost
    cases he : passes base with
    | false =>
      have h₁ : Works (counterStep k test) C S none := by
        simpa only [ite_eq_right h0, he, Bool.false_eq_true, ite_false] using hstep
      have hno : ¬∀ i < count.succ, passes (base + i) = true := by
        intro h
        have h' := h 0 (Nat.succ_pos _)
        rw [Nat.add_zero, he] at h'
        cases h'
      have htime : C ≤ (count.succ + 1) * C := calc
        C = 1 * C := (Nat.one_mul C).symm
        _ ≤ (count.succ + 1) * C := Nat.mul_le_mul_right _ (by omega)
      simpa only [testCounter, ite_eq_right hno] using (repeat_fail h₁).mono htime
    | true =>
      let T := counterStore k S base 1
      have h₁ : Works (counterStep k test) C S (some (true, T)) := by
        simpa only [ite_eq_right h0, he, ite_true] using hstep
      have h01 : k 0 ≠ k 1 := k.injective.ne (by decide)
      have h02 : k 0 ≠ k 2 := k.injective.ne (by decide)
      have h12 : k 1 ≠ k 2 := k.injective.ne (by decide)
      have h30 : k 3 ≠ k 0 := k.injective.ne (by decide)
      have h31 : k 3 ≠ k 1 := k.injective.ne (by decide)
      have h32 : k 3 ≠ k 2 := k.injective.ne (by decide)
      have hTc : T (k 1) = encodeNat (base + 1) := by
        simp only [T, counterStore, setTwo, update_of_ne h12, update_self]
      have hTt : T (k 3) = [] := by
        simp only [T, counterStore, setTwo, update_of_ne h30, update_of_ne h31,
          update_of_ne h32, ht]
      have hTf : (T (k 0)).length = count := by
        simp only [T, counterStore, setTwo, update_of_ne h02, update_of_ne h01,
          update_self, List.length_drop, hcount]
        omega
      have hstate (i : ℕ) : counterStore k T (base + 1) i = counterStore k S base (i + 1) :=
        counter_store_next k S base i
      have hnext (i : ℕ) : base + 1 + i = base + (i + 1) := by omega
      have hroomT (i : ℕ) (hi : i ≤ count) : (encodeNat (base + 1 + i)).length ≤ room := by
        rw [hnext]
        exact hroom _ (by omega)
      have hrowT (i : ℕ) (hi : i < count) :
          CounterRowWorks test perRow (counterStore k T (base + 1) i) (passes (base + 1 + i)) := by
        rw [hstate, hnext]
        exact hrow _ (by omega)
      have hRec := ih T (base + 1) hTf hTc hTt hroomT hrowT
      have hAll : (∀ i < count.succ, passes (base + i) = true) ↔
          ∀ i < count, passes (base + 1 + i) = true := by
        constructor
        · intro h i hi
          rw [hnext]
          exact h _ (by omega)
        · intro h i hi
          cases i with
          | zero => simpa only [Nat.add_zero] using he
          | succ i =>
            rw [show base + i.succ = base + 1 + i by omega]
            exact h i (by omega)
      have hrec : Works (testCounter k test) ((count + 1) * C) T
          (if ∀ i < count.succ, passes (base + i) = true then
            some ((), counterStore k S base count.succ) else none) := by
        simpa only [hAll, hstate] using hRec
      have hrun := repeat_more h₁ hrec
      have hh : C + (count + 1) * C = (count.succ + 1) * C := by
        have heq : count.succ + 1 = 1 + (count + 1) := by omega
        rw [heq]
        simpa only [Nat.one_mul] using (Nat.add_mul 1 (count + 1) C).symm
      simpa only [testCounter, hh] using hrun

open Classical in
/-- **Compose store-preserving Boolean row tests into an actual bounded scan.**

Source: derived here. -/
theorem testCounter_run (k : Fin 4 ↪ K) (test : Program K Bool) (S : Store K)
    (base count room perRow : ℕ) (passes : ℕ → Bool)
    (hcount : (S (k 0)).length = count) (hc : S (k 1) = encodeNat base) (ht : S (k 3) = [])
    (hroom : ∀ i ≤ count, (encodeNat (base + i)).length ≤ room)
    (hrow : ∀ i < count, Works test perRow (counterStore k S base i)
      (some (passes (base + i), counterStore k S base i))) :
    Works (testCounter k test) ((count + 1) * (perRow + 2 * room + 6)) S
      (if ∀ i < count, passes (base + i) = true then some ((), counterStore k S base count)
        else none) :=
  testCounter_checked_run k test S base count room perRow passes hcount hc ht hroom
    (fun i hi => Or.inl (hrow i hi))

-- The callback may write its output before the physical counter is advanced.
noncomputable def counterFoldStep (k : Fin 4 ↪ K) (row : Program K Unit) : Program K Bool :=
  bind (hasWord (k 0)) fun more => if more then bind row (fun _ => advanceCounter k) else pure false

/-- **Execute a store-changing row program once per physical fuel bit.** The callback may
reject. On success its stores are carried to the next row, after advancing the counter.

Source: derived here. -/
noncomputable def counterFold (k : Fin 4 ↪ K) (row : Program K Unit) : Program K Unit :=
  iterate (counterFoldStep k row)

/-- **The exact transition requirement for one row of a physical fold.** A passing row
provides the store before the counter advance; a failing row takes the failure exit.

Source: derived here. -/
def CounterFoldRow (k : Fin 4 ↪ K) (row : Program K Unit) (S T : Store K)
    (index room perRow : ℕ) (pass : Bool) : Prop :=
  if pass then ∃ U, Works row perRow S (some ((), U)) ∧
    U (k 1) = encodeNat index ∧ U (k 3) = [] ∧ (U (k 1)).length ≤ room ∧
    counterStore k U index 1 = T
  else Works row perRow S none

open Classical in
/-- **Actual polynomial-time composition of store-changing rows.** When all rows pass,
the machine reaches the stated final store. Otherwise it fails at the first bad row.

Source: derived here. -/
theorem counterFold_run (k : Fin 4 ↪ K) (row : Program K Unit)
    (states : ℕ → Store K) (count base room perRow : ℕ) (passes : ℕ → Bool)
    (hStop : states count (k 0) = []) (hLive : ∀ i < count, states i (k 0) ≠ [])
    (hRows : ∀ i < count,
      CounterFoldRow k row (states i) (states (i + 1)) (base + i) room perRow (passes i)) :
    Works (counterFold k row) ((count + 1) * (perRow + 2 * room + 6)) (states 0)
      (if ∀ i < count, passes i = true then some ((), states count) else none) := by
  let C := perRow + 2 * room + 6
  let P := counterFoldStep k row
  let cont (more : Bool) := if more then bind row (fun _ => advanceCounter k) else pure false
  have hrun (m : ℕ) : ∀ i, i + m = count → Works (counterFold k row) ((m + 1) * C) (states i)
      (if ∀ j, i ≤ j → j < count → passes j = true then some ((), states count) else none) := by
    induction m with
    | zero =>
      intro i hi
      have hi' : i = count := by omega
      subst i
      have hPeek : Works (hasWord (k 0)) 1 (states count) (some (false, states count)) := by
        simpa only [hStop, List.isEmpty_nil, Bool.not_true] using hasWord_run (k 0) (states count)
      have hStep : Works P C (states count) (some (false, states count)) :=
        (bind_some (q := cont) hPeek (pure_run false (states count))).mono (by dsimp [C]; omega)
      have hAll : ∀ j, count ≤ j → j < count → passes j = true := fun _ hj hlt =>
        (hlt.not_ge hj).elim
      simpa only [counterFold, ite_eq_left hAll, Nat.zero_add, Nat.one_mul] using repeat_stop hStep
    | succ m ih =>
      intro i hi
      have hi' : i < count := by omega
      have hPeek : Works (hasWord (k 0)) 1 (states i) (some (true, states i)) := by
        have H := hasWord_run (k 0) (states i)
        cases h : states i (k 0) with
        | nil => exact (hLive i hi' h).elim
        | cons x xs => simpa only [h, List.isEmpty_cons, Bool.not_false] using H
      have hR := hRows i hi'
      unfold CounterFoldRow at hR
      by_cases hp : passes i = true
      · rw [ite_eq_left hp] at hR
        obtain ⟨U, hRow, hBin, hTmp, hLen, hU⟩ := hR
        have hAdvance := advanceCounter_run k U (base + i) hBin hTmp
        rw [hU] at hAdvance
        have hStep : Works P C (states i) (some (true, states (i + 1))) := by
          have H := bind_some (q := cont) hPeek
            (bind_some (q := fun _ : Unit => advanceCounter k) hRow hAdvance)
          apply H.mono
          dsimp only [C]
          omega
        have hn : i + 1 + m = count := by omega
        have hRest := ih (i + 1) hn
        have hTests : (∀ j, i + 1 ≤ j → j < count → passes j = true) ↔
            ∀ j, i ≤ j → j < count → passes j = true := by
          constructor
          · intro H j hj hlt
            by_cases he : j = i
            · exact he ▸ hp
            · exact H j (by omega) hlt
          · intro H j hj hlt
            exact H j (by omega) hlt
        have hTime : C + (m + 1) * C = (m.succ + 1) * C := by
          rw [Nat.succ_eq_add_one, Nat.add_mul (m + 1) 1 C, Nat.one_mul]
          omega
        have H := repeat_more hStep hRest
        simpa only [counterFold, hTime, hTests] using H
      · rw [ite_eq_right hp] at hR
        have hStep : Works P C (states i) none := by
          have H := bind_some (q := cont) hPeek
            (bind_none (q := fun _ : Unit => advanceCounter k) hR)
          apply H.mono
          dsimp only [C]
          omega
        have hn : ¬ ∀ j, i ≤ j → j < count → passes j = true := fun H => hp (H i le_rfl hi')
        have hTime : C ≤ (m.succ + 1) * C := calc
          C = 1 * C := (Nat.one_mul C).symm
          _ ≤ (m.succ + 1) * C := Nat.mul_le_mul_right _ (by omega)
        simpa only [counterFold, ite_eq_right hn] using (repeat_fail hStep).mono hTime
  have hTests : (∀ j, 0 ≤ j → j < count → passes j = true) ↔
      ∀ j < count, passes j = true := by simp only [Nat.zero_le, true_implies]
  simpa only [hTests] using hrun count 0 (Nat.zero_add count)

/-- **Advancing the canonical counter by zero rows preserves the complete store.**

Source: derived here. -/
theorem counterStore_zero (k : Fin 4 ↪ K) (S : Store K) (base : ℕ)
    (hc : S (k 1) = encodeNat base) : counterStore k S base 0 = S :=
  counter_store_zero k S base hc

/-- **Advancing the exact counter from a stored row agrees with one more advance.**

Source: derived here. -/
theorem counterStore_succ (k : Fin 4 ↪ K) (S : Store K) (base i : ℕ) :
    counterStore k (counterStore k S base i) (base + i) 1 = counterStore k S base (i + 1) := by
  let T := counterStore k S base i
  have h01 : k 0 ≠ k 1 := k.injective.ne (by decide)
  have h02 : k 0 ≠ k 2 := k.injective.ne (by decide)
  have hT0 : T (k 0) = (S (k 0)).drop i := by
    simp only [T, counterStore, setTwo, update_of_ne h02, update_of_ne h01, update_self]
  have hT2 : T (k 2) = List.replicate i true ++ S (k 2) := update_self _ _ _
  change update (setTwo T (k 0) (k 1) ((T (k 0)).drop 1) (encodeNat (base + i + 1)))
    (k 2) (List.replicate 1 true ++ T (k 2)) = _
  rw [hT0, hT2, List.drop_drop, ← List.append_assoc, ← List.replicate_add,
    Nat.add_comm 1 i, Nat.add_assoc base i 1]
  funext j
  by_cases h2 : j = k 2
  · subst j
    simp only [counterStore, update_self]
  by_cases h1 : j = k 1
  · subst j
    simp only [counterStore, setTwo, update_of_ne h2, update_self]
  by_cases h0 : j = k 0
  · subst j
    simp only [counterStore, setTwo, update_of_ne h2, update_of_ne h1, update_self]
  simp only [T, counterStore, setTwo, update_of_ne h0, update_of_ne h1, update_of_ne h2]

/-- **A write outside the three counter fields commutes with advancing the counter.**

Source: derived here. -/
theorem counterStore_update_else (k : Fin 4 ↪ K) (S : Store K) (base i : ℕ) (j : K)
    (w : List Bool) (h0 : j ≠ k 0) (h1 : j ≠ k 1) (h2 : j ≠ k 2) :
    counterStore k (update S j w) base i = update (counterStore k S base i) j w := by
  funext z
  unfold counterStore setTwo
  rw [update_of_ne h0.symm, update_of_ne h2.symm]
  by_cases hj : z = j
  · subst z
    simp only [update_self, update_of_ne h0, update_of_ne h1, update_of_ne h2]
  by_cases hf : z = k 0
  · subst z
    have h01 : k 0 ≠ k 1 := k.injective.ne (by decide)
    have h02 : k 0 ≠ k 2 := k.injective.ne (by decide)
    simp only [update_self, update_of_ne h01, update_of_ne h02, update_of_ne hj]
  by_cases hb : z = k 1
  · subst z
    have h12 : k 1 ≠ k 2 := k.injective.ne (by decide)
    simp only [update_self, update_of_ne h12, update_of_ne hj]
  by_cases hu : z = k 2
  · subst z
    simp only [update_self, update_of_ne hj]
  simp only [update_of_ne hf, update_of_ne hb, update_of_ne hu, update_of_ne hj]

end Cslib.Complexity.PolynomialEncoding.StackWords
