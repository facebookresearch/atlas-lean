/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.Poly.Nat

/-!
# List combinators computed through raw encodings

A left fold whose accumulator stays polynomially long is computed through raw encodings
(`polyRep_foldl`). From it: `List.flatMap` and `List.map` with a body that may read the whole
input (`polyRep_flatMap`, `polyRep_map`), `List.filter`, `List.range` of a number bounded by a
polynomial in the input length (`polyRep_range_of_le`), and the unrolling of a fixed list of
indices (`polyRep_flatMap_const`).
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Poly

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability

variable {α β γ E A : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding E] [BitstringEncoding A]

theorem encode_nil' : bitEncode ([] : List α) = [] := rfl

theorem length_le_encode (l : List α) : l.length ≤ (bitEncode l).length :=
  Cslib.Complexity.PolynomialEncoding.length_le_encode_list l

theorem length_encode_drop_le (l : List α) (i : ℕ) :
    (bitEncode (l.drop i)).length ≤ (bitEncode l).length := by
  conv_rhs => rw [← List.take_append_drop i l, encode_append']
  simp

theorem length_encode_le_of_mem {l : List α} {a : α} (h : a ∈ l) :
    (bitEncode a).length < (bitEncode l).length := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  rw [encode_append', encode_cons', List.length_append, List.length_append, length_delimit]
  omega

/-! ### Folds -/

/-- **One step of a fold.** On (environment $e$, accumulator $t$, remaining list $l$), unless $l$
is empty, it replaces $t$ by $g((e, t), a)$ for the first element $a$ of $l$ and drops $a$. -/
def foldStep [Inhabited α] (g : (E × A) × α → A) (s : E × A × List α) : E × A × List α :=
  cond s.2.2.isEmpty s (s.1, g ((s.1, s.2.1), s.2.2.headD default), s.2.2.tail)

omit [BitstringEncoding α] [BitstringEncoding E] [BitstringEncoding A] in
theorem foldStep_iterate [Inhabited α] (g : (E × A) × α → A) (i : ℕ) :
    ∀ (e : E) (t : A) (l : List α), i ≤ l.length →
      (foldStep g)^[i] (e, t, l) =
        (e, (l.take i).foldl (fun t a => g ((e, t), a)) t, l.drop i) := by
  induction i with
  | zero => intro e t l _; simp
  | succ i ih =>
    intro e t l hi
    cases l with
    | nil => simp at hi
    | cons a l =>
      rw [Function.iterate_succ_apply]
      simp only [foldStep, List.isEmpty_cons, Bool.cond_false, List.headD_cons, List.tail_cons]
      rw [ih _ _ _ (by simpa using hi)]
      rfl

/-- **Folds through raw encodings.** If $g$ is computed through raw encodings and every partial
fold of a prefix has an encoding of length at most $q(|e(e, t, l)|)$, then the left fold
$(e, t, l) \mapsto \mathrm{foldl}\,(t' a \mapsto g((e, t'), a))\, t\, l$ is computed through raw
encodings. -/
theorem polyRep_foldl [Inhabited α] {g : (E × A) × α → A} (hg : PolyRep g) (q : Polynomial ℕ)
    (hb : ∀ (e : E) (t : A) (l : List α), ∀ i ≤ l.length,
      (bitEncode ((l.take i).foldl (fun t a => g ((e, t), a)) t)).length ≤
        q.eval (bitEncode (e, t, l)).length) :
    PolyRep (fun s : E × A × List α => s.2.2.foldl (fun t a => g ((s.1, t), a)) s.2.1) := by
  have hstep : PolyRep (foldStep g) := by
    unfold foldStep
    fun_prop
  have hloop := PolyRep.loop hstep (fun s => s.2.2.length)
    (2 * q + Polynomial.C 3 * Polynomial.X + Polynomial.C 2)
    (fun s h => by
      rcases s with ⟨e, t, l⟩
      simp only at h
      rw [List.eq_nil_of_length_eq_zero h]
      rfl)
    (fun s h => by
      rcases s with ⟨e, t, l⟩
      cases l <;> simp_all [foldStep])
    (fun s => by
      rcases s with ⟨e, t, l⟩
      have := length_le_encode l
      simp only [length_encode_prod, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_X]
      omega)
    (fun s i hi => by
      rcases s with ⟨e, t, l⟩
      simp only at hi
      rw [foldStep_iterate g i e t l hi]
      have h1 := hb e t l i hi
      have h2 := length_encode_drop_le l i
      simp only [length_encode_prod] at h1 ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_C, Polynomial.eval_X]
      omega)
  refine polyRep_of_eq (polyRep_fst (polyRep_snd hloop)) (fun s => ?_)
  rcases s with ⟨e, t, l⟩
  simp only
  rw [foldStep_iterate g _ e t l le_rfl, List.take_length]

/-! ### Flat maps, maps and filters -/

omit [BitstringEncoding α] in
theorem length_encode_flatten_map_le (l : List α) (h : α → List β) (M : ℕ)
    (hM : ∀ a ∈ l, (bitEncode (h a)).length ≤ M) :
    (bitEncode (l.map h).flatten).length ≤ l.length * M := by
  induction l with
  | nil => simp [encode_nil']
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, encode_append', List.length_append,
      List.length_cons]
    have := hM a (by simp)
    have := ih (fun b hb => hM b (by simp [hb]))
    rw [Nat.succ_mul]
    omega

omit [BitstringEncoding α] [BitstringEncoding β] in
theorem foldl_append_map (l : List α) (h : α → List β) (t : List β) :
    l.foldl (fun t a => t ++ h a) t = t ++ (l.map h).flatten := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih => simp [ih, List.append_assoc]

omit [BitstringEncoding α] [BitstringEncoding β] in
theorem flatMap_eq_flatten (l : List α) (h : α → List β) : l.flatMap h = (l.map h).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- **Flat maps through raw encodings.** If $f$ is computed through raw encodings, so is
$s \mapsto \mathrm{flatMap}\,(a \mapsto f(e(s), a))\,(l(s))$ for maps $e$ and $l$ computed
through raw encodings. -/
theorem polyRep_flatMapE [Inhabited α] {f : E × α → List β} (hf : PolyRep f) {e : γ → E}
    {l : γ → List α} (he : PolyRep e) (hl : PolyRep l) :
    PolyRep (fun x => (l x).flatMap (fun a => f (e x, a))) := by
  obtain ⟨qf, hqf⟩ := hf.length_le
  have hg : PolyRep (fun p : (E × List β) × α => p.1.2 ++ f (p.1.1, p.2)) := by fun_prop
  have hfold := polyRep_foldl hg (Polynomial.X + Polynomial.X * qf) (fun e' t l' i hi => by
    simp only
    rw [foldl_append_map, encode_append']
    set L := (bitEncode (e', t, l')).length with hL
    have hLe : (bitEncode (e', t, l')).length =
        2 * (bitEncode e').length + 1 + (2 * (bitEncode t).length + 1 + (bitEncode l').length) :=
      by simp only [length_encode_prod]
    have hM : ∀ a ∈ l'.take i, (bitEncode (f (e', a))).length ≤ qf.eval L := by
      intro a ha
      refine (hqf (e', a)).trans (eval_mono' qf ?_)
      have := length_encode_le_of_mem (List.mem_of_mem_take ha)
      rw [length_encode_prod]
      omega
    have h1 := length_encode_flatten_map_le (l'.take i) (fun a => f (e', a)) _ hM
    have h2 : (l'.take i).length ≤ L := by
      have := length_le_encode l'
      simp only [List.length_take]
      omega
    have h3 : (l'.take i).length * qf.eval L ≤ L * qf.eval L := Nat.mul_le_mul_right _ h2
    simp only [List.length_append, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    omega)
  have hinit : PolyRep (fun x => ((e x, [], l x) : E × List β × List α)) := by fun_prop
  refine polyRep_of_eq (polyRep_comp hfold hinit) (fun x => ?_)
  simp only
  rw [foldl_append_map, List.nil_append, flatMap_eq_flatten]

@[fun_prop]
theorem polyRep_flatMap [Inhabited α] {f : γ → α → List β} {l : γ → List α}
    (hf : PolyRep (fun p : γ × α => f p.1 p.2)) (hl : PolyRep l) :
    PolyRep (fun x => (l x).flatMap (f x)) :=
  polyRep_flatMapE hf polyRep_id hl

@[fun_prop]
theorem polyRep_map [Inhabited α] {f : γ → α → β} {l : γ → List α}
    (hf : PolyRep (fun p : γ × α => f p.1 p.2)) (hl : PolyRep l) :
    PolyRep (fun x => (l x).map (f x)) := by
  have h : PolyRep (fun x => (l x).flatMap (fun a => [f x a])) :=
    polyRep_flatMap (f := fun x a => [f x a]) (by fun_prop) hl
  refine polyRep_of_eq h (fun x => ?_)
  induction l x with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]

@[fun_prop]
theorem polyRep_filter [Inhabited α] {p : γ → α → Bool} {l : γ → List α}
    (hp : PolyRep (fun q : γ × α => p q.1 q.2)) (hl : PolyRep l) :
    PolyRep (fun x => (l x).filter (p x)) := by
  have h : PolyRep (fun x => (l x).flatMap (fun a => cond (p x a) [a] [])) :=
    polyRep_flatMap (f := fun x a => cond (p x a) [a] []) (by fun_prop) hl
  refine polyRep_of_eq h (fun x => ?_)
  induction l x with
  | nil => rfl
  | cons a t ih =>
    cases hpa : p x a <;> rw [List.flatMap_cons, ih, List.filter_cons, hpa] <;> rfl

/-- **Unrolling a fixed list of indices.** For a fixed list $L$ and maps $h_i$ computed through raw
encodings, $x \mapsto \mathrm{flatMap}\,(i \mapsto h_i(x))\,L$ is computed through raw encodings. -/
theorem polyRep_flatMap_const {ι : Type} (L : List ι) {h : ι → α → List β}
    (hh : ∀ i ∈ L, PolyRep (h i)) : PolyRep (fun x => L.flatMap (fun i => h i x)) := by
  induction L with
  | nil => exact polyRep_const []
  | cons i L ih =>
    simp only [List.flatMap_cons]
    exact polyRep_append (hh i (by simp)) (ih (fun j hj => hh j (by simp [hj])))

/-! ### Ranges -/

/-- **One step of building a range.** On ((bound $n$, (list, counter $k$)), budget symbol), append
$k$ and increment it when $k < n$. -/
def rangeG (p : (ℕ × (List ℕ × ℕ)) × Bool) : List ℕ × ℕ :=
  cond (decide (p.1.2.2 < p.1.1)) (p.1.2.1 ++ [p.1.2.2], p.1.2.2 + 1) p.1.2

theorem rangeG_foldl (n : ℕ) (w : List Bool) (k : ℕ) (t : List ℕ) :
    w.foldl (fun t' a => rangeG ((n, t'), a)) (t, k) =
      (t ++ List.range' k (min w.length (n - k)), k + min w.length (n - k)) := by
  induction w generalizing k t with
  | nil => simp
  | cons a w ih =>
    simp only [List.foldl_cons, List.length_cons]
    by_cases h : k < n
    · have : rangeG ((n, (t, k)), a) = (t ++ [k], k + 1) := by simp [rangeG, h]
      rw [this, ih (k + 1) _]
      have e : min (w.length + 1) (n - k) = min w.length (n - (k + 1)) + 1 := by omega
      rw [e, List.range'_succ]
      simp only [List.append_assoc, List.singleton_append, Prod.mk.injEq, true_and]
      omega
    · have : rangeG ((n, (t, k)), a) = (t, k) := by simp [rangeG, h]
      rw [this, ih k _]
      have e1 : min w.length (n - k) = 0 := by omega
      have e2 : min (w.length + 1) (n - k) = 0 := by omega
      rw [e1, e2]

theorem length_encodeNat_le_add {a k W : ℕ} (h : a < k + W + 1) :
    (encodeNat a).length ≤ (encodeNat k).length + W + 1 := by
  apply length_encodeNat_le_of_lt
  have hk := lt_two_pow_length k
  have hW : W + 1 ≤ 2 ^ (W + 1) := Nat.lt_two_pow_self.le
  have hk' : k + 1 ≤ 2 ^ (encodeNat k).length := hk
  rw [show (encodeNat k).length + W + 1 = (encodeNat k).length + (W + 1) by ring, pow_add]
  nlinarith [Nat.mul_le_mul hk' hW]

theorem length_encode_range'_le (k m W : ℕ) (hm : m ≤ W) :
    (bitEncode (List.range' k m)).length ≤ m * (2 * ((encodeNat k).length + W + 1) + 1) := by
  have := length_encode_flatten_map_le (List.range' k m) (fun a => [a])
    (2 * ((encodeNat k).length + W + 1) + 1)
    (fun a ha => by
      simp only [List.mem_range'_1] at ha
      rw [encode_cons', encode_nil', List.append_nil, length_delimit]
      have := length_encodeNat_le_add (a := a) (k := k) (W := W) (by omega)
      change 2 * (encodeNat a).length + 1 ≤ _
      omega)
  have e : ((List.range' k m).map fun a => [a]).flatten = List.range' k m := by
    induction (List.range' k m) with
    | nil => rfl
    | cons a t ih => simp [ih]
  rw [e] at this
  simpa using this

/-- **Ranges of polynomially bounded numbers.** If $n$ is computed through raw encodings and
$n(x) \le q(|e(x)|)$ for a polynomial $q$, then $x \mapsto [0, 1, \dots, n(x) - 1]$ is computed
through raw encodings. -/
theorem polyRep_range_of_le {n : γ → ℕ} (hn : PolyRep n) (q : Polynomial ℕ)
    (hq : ∀ x, n x ≤ q.eval (bitEncode x).length) : PolyRep (fun x => List.range (n x)) := by
  have hbud : PolyRep (fun x : γ => List.replicate (q.eval (bitEncode x).length) false) :=
    ⟨fun s => bitEncode (List.replicate (q.eval s.length) false),
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize q).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  have hg : PolyRep rangeG := by unfold rangeG; fun_prop
  have hfold := polyRep_foldl hg
    (Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 10 * Polynomial.X + 1)
    (fun n' t w i hi => by
      rcases t with ⟨t, k⟩
      rw [rangeG_foldl]
      set m := min (w.take i).length (n' - k)
      have hmW : m ≤ w.length := by simp only [m, List.length_take]; omega
      set L := (bitEncode (n', (t, k), w)).length
      have hLe : L = 2 * (encodeNat n').length + 1 +
          (2 * (2 * (bitEncode t).length + 1 + (encodeNat k).length) + 1 +
            (bitEncode w).length) := by
        simp only [L, length_encode_prod, length_encode_nat]
      have hw := length_le_encode w
      have h1 := length_encode_range'_le k m w.length hmW
      have h2 : (encodeNat (k + m)).length ≤ (encodeNat k).length + w.length + 1 :=
        length_encodeNat_le_add (by omega)
      have h3 : m * (2 * ((encodeNat k).length + w.length + 1) + 1) ≤ L * (2 * (L + L + 1) + 1)
        := Nat.mul_le_mul (by omega) (by omega)
      rw [length_encode_prod, encode_append', List.length_append, length_encode_nat]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
      nlinarith)
  have hinit : PolyRep (fun x =>
      ((n x, (([] : List ℕ), 0), List.replicate (q.eval (bitEncode x).length) false) :
        ℕ × (List ℕ × ℕ) × List Bool)) := by fun_prop
  refine polyRep_of_eq (polyRep_fst (polyRep_comp hfold hinit)) (fun x => ?_)
  simp only
  rw [rangeG_foldl]
  have := hq x
  simp only [List.length_replicate, Nat.sub_zero, List.nil_append,
    show min (q.eval (bitEncode x).length) (n x) = n x by omega, List.range_eq_range']

end Cslib.Complexity.TQBF.Poly
