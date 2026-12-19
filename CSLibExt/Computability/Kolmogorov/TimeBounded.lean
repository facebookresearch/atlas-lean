/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Basic
public import CSLibExt.Computability.Machines.Turing.MultiTape.Code
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log

/-!
# Time-bounded Kolmogorov complexity and Levin's Kt

A fixed finite binary multitape machine is given by a transition table. Its clocked evaluator
counts actual transitions and returns an output only on halting. The conditional measures use
the paired input `pairDescribe p y` and charge for the bits of `p` only.

The eventual output of the machine is partial recursive: search the primitive recursive clocked
evaluation for its first defined value. This lets the additive optimality of the universal
partial-recursive description method compare its complexity with the machine-specific minima.

The literal-program bound is separate from program-prefix universality. Delaying any output by
a number of transitions at least the square of its length preserves eventual outputs but defeats
linear clocks; the precise missing hypothesis is discussed in the linked page-problem issue.

## References

* S. Hirahara, *Non-black-box Worst-case to Average-case Reductions within NP*, ECCC TR18-138,
  revision 1 (2019-02-28), Definition 3.2 (program-length minimum under a fixed clock).
* Y. Liu and R. Pass, *Characterizing Derandomization Through Hardness of Levin-Kolmogorov
  Complexity*, ECCC TR22-084 (2022), §2.1, Definition 2.1 (conditional rounded logarithmic cost).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Kolmogorov

open Cslib.Turing.MultiTapeTM

variable {k : ℕ}

private noncomputable def minimumCost {α : Type} (cost : α → ℕ) (ok : α → Prop) : ℕ∞ :=
  ⨅ a : {a // ok a}, (cost a : ℕ∞)

private theorem minimumCost_le {α : Type} {cost : α → ℕ} {ok : α → Prop} {a : α}
    (ha : ok a) : minimumCost cost ok ≤ (cost a : ℕ∞) :=
  iInf_le (fun a : {a // ok a} ↦ (cost a : ℕ∞)) ⟨a, ha⟩

private theorem minimumCost_eq_top_iff {α : Type} {cost : α → ℕ} {ok : α → Prop} :
    minimumCost cost ok = ⊤ ↔ ¬ ∃ a, ok a := by
  rw [minimumCost, ENat.iInf_natCast_eq_top]
  exact ⟨fun h ⟨a, ha⟩ ↦ h.false ⟨a, ha⟩, fun h ↦ ⟨fun a ↦ h ⟨a.val, a.property⟩⟩⟩

private theorem minimumCost_attained {α : Type} {cost : α → ℕ} {ok : α → Prop}
    (h : ∃ a, ok a) : ∃ a, ok a ∧ minimumCost cost ok = (cost a : ℕ∞) := by
  obtain ⟨a, ha⟩ := h
  let _ : Nonempty {a // ok a} := ⟨⟨a, ha⟩⟩
  obtain ⟨b, hb⟩ := ENat.exists_eq_iInf (fun b : {b // ok b} ↦ (cost b : ℕ∞))
  exact ⟨b.val, b.property, hb.symm⟩

private noncomputable def levinCost (U : Code k) (input : List Bool → List Bool)
    (x : List Bool) : ℕ∞ :=
  minimumCost (fun pt : List Bool × ℕ ↦ pt.1.length + Nat.clog 2 pt.2)
    fun pt ↦ 0 < pt.2 ∧ U.evalSteps (input pt.1) pt.2 = some x

/-- **Time-bounded Kolmogorov complexity.** For a fixed finite deterministic binary multitape
machine $U$, a function $t:\mathbb{N}\to\mathbb{N}$ and a binary string $x$, $K_U^t(x)$ is
the least length of a binary program on which $U$ halts with output $x$ within $t(|x|)$
transitions, or $+\infty$ if no such program exists. No monotonicity or computability of $t$
is assumed.

Source: S. Hirahara, *Non-black-box Worst-case to Average-case Reductions within NP*,
ECCC TR18-138, revision 1 (2019-02-28), Definition 3.2, for the bounded minimum at an integer
clock in its universal oracle-machine model. The length-indexed clock, finite multitape
model without an oracle, and empty-minimum convention are specified here.
-/
noncomputable def KTime (U : Code k) (t : ℕ → ℕ) (x : List Bool) : ℕ∞ :=
  ⨅ p : {p : List Bool // U.evalSteps p (t x.length) = some x}, (p.val.length : ℕ∞)

/-- **Unconditional Levin complexity.** For a fixed finite deterministic binary multitape machine
$U$ and a binary string $x$, $Kt_U(x)$ is the least $|p|+\lceil\log_2\tau\rceil$ over binary
programs $p$ and positive integer clocks $\tau$ such that $U$ halts with output $x$ on $p$
within $\tau$ transitions. The minimum is $+\infty$ if no such pair exists.

Source: Y. Liu and R. Pass, *Characterizing Derandomization Through Hardness of
Levin-Kolmogorov Complexity*, ECCC TR22-084 (2022), §2.1, Definition 2.1, for the conditional
length-plus-rounded-logarithm cost under a fixed universal machine with polynomial simulation
overhead. The unconditional input, finite multitape model without that overhead hypothesis,
positive base-two clock cost, and empty-minimum convention are specified here.
-/
noncomputable def Kt (U : Code k) (x : List Bool) : ℕ∞ :=
  ⨅ pt : {pt : List Bool × ℕ // 0 < pt.2 ∧ U.evalSteps pt.1 pt.2 = some x},
    ((pt.val.1.length + Nat.clog 2 pt.val.2 : ℕ) : ℕ∞)

/-- **Conditional time-bounded Kolmogorov complexity.** For a finite deterministic binary
multitape machine $U$, a clock function $t:\mathbb{N}\to\mathbb{N}$, an output string $x$ and
an auxiliary string $y$, all strings binary, $K_U^t(x\mid y)$ is the least $|p|$ over programs
$p$ on which $U$ halts with $x$ within $t(|x|)$ transitions on input $1^{|p|}0py$. The prefix
and $y$ are not charged in $|p|$; the minimum is $+\infty$ when no program meets the clock.

Source: S. Hirahara, *Non-black-box Worst-case to Average-case Reductions within NP*,
ECCC TR18-138, revision 1 (2019-02-28), Definition 3.2, for the bounded minimum at an integer
clock in its universal oracle-machine model. Conditioning by the displayed binary framing,
the length-indexed clock, concrete machine model, and empty minimum are specified here.
-/
noncomputable def KTimeCond (U : Code k) (t : ℕ → ℕ) (x y : List Bool) : ℕ∞ :=
  ⨅ p : {p : List Bool // U.evalSteps (pairDescribe p y) (t x.length) = some x},
    (p.val.length : ℕ∞)

/-- **Conditional Levin complexity.** Let $U$ be a finite deterministic binary multitape machine
and let $x,y$ be binary strings. Then $Kt_U(x\mid y)$ is the least $|p|+\lceil\log_2\tau\rceil$
over the binary programs $p$ and positive integer clocks $\tau$ for which $U$ on input
$1^{|p|}0py$ halts with output $x$ within $\tau$ transitions. Only $p$ contributes to the length
term; when no pair qualifies the value is $+\infty$.

Source: Y. Liu and R. Pass, *Characterizing Derandomization Through Hardness of
Levin-Kolmogorov Complexity*, ECCC TR22-084 (2022), §2.1, Definition 2.1, for the conditional
length-plus-rounded-logarithm minimum under a fixed universal machine with polynomial
simulation overhead. The exact binary framing, finite multitape model without that hypothesis,
positive base-two clock cost, and empty-minimum convention are specified here.
-/
noncomputable def KtCond (U : Code k) (x y : List Bool) : ℕ∞ :=
  ⨅ pt : {pt : List Bool × ℕ // 0 < pt.2 ∧ U.evalSteps (pairDescribe pt.1 y) pt.2 = some x},
    ((pt.val.1.length + Nat.clog 2 pt.val.2 : ℕ) : ℕ∞)

/-- **Machine-specific unbounded description complexity.** For a finite deterministic binary
multitape machine $U$ and a binary string $x$, $K_U(x)$ is the least length of a binary program
$p$ for which $U$ on $p$ eventually halts with output $x$, or $+\infty$ if there is none.

Source: Derived here by dropping the clock from the machine-specific bounded minimum.
-/
noncomputable def KU (U : Code k) (x : List Bool) : ℕ∞ :=
  ⨅ p : {p : List Bool // U.toTM.Computes p x}, (p.val.length : ℕ∞)

/-- **Exactly when bounded complexity is infinite.** For a finite deterministic binary multitape
machine $U$, a function $t:\mathbb{N}\to\mathbb{N}$ and a binary string $x$, $K_U^t(x)=+\infty$
if and only if no binary program makes $U$ halt with output $x$ within $t(|x|)$ transitions.

Source: Derived here.
-/
theorem KTime_eq_top_iff (U : Code k) (t : ℕ → ℕ) (x : List Bool) :
    KTime U t x = ⊤ ↔ ¬ ∃ p, U.evalSteps p (t x.length) = some x :=
  minimumCost_eq_top_iff

/-- **Attainment of the bounded program length.** Fix a finite deterministic binary multitape
machine $U$, a function $t:\mathbb{N}\to\mathbb{N}$ and a binary string $x$. If $U$ halts with
$x$ on some binary program within $t(|x|)$ transitions, then there is such a program of length
exactly $K_U^t(x)$.

Source: Derived here.
-/
theorem KTime_attained (U : Code k) (t : ℕ → ℕ) (x : List Bool)
    (h : ∃ p, U.evalSteps p (t x.length) = some x) :
    ∃ p, U.evalSteps p (t x.length) = some x ∧ KTime U t x = (p.length : ℕ∞) :=
  minimumCost_attained h

/-- **A program bounds time-bounded complexity.** Let $U$ be a finite deterministic binary
multitape machine, $t:\mathbb{N}\to\mathbb{N}$ a clock function, and $p,x$ binary strings. If
$U$ on $p$ halts with output $x$ within $t(|x|)$ transitions, then $K_U^t(x)\le |p|$.

Source: Derived here.
-/
theorem KTime_le_of_evalSteps {U : Code k} {t : ℕ → ℕ} {x p : List Bool}
    (h : U.evalSteps p (t x.length) = some x) : KTime U t x ≤ (p.length : ℕ∞) :=
  minimumCost_le h

/-- **Antitonicity in the time bound.** For a finite deterministic binary multitape machine $U$ and
a binary string $x$, let $s,t:\mathbb{N}\to\mathbb{N}$ satisfy $s(n)\le t(n)$ for every $n$.
Then $K_U^t(x)\le K_U^s(x)$ in the extended natural numbers.

Source: Derived here.
-/
theorem KTime_antitone (U : Code k) (x : List Bool) : Antitone fun t : ℕ → ℕ ↦ KTime U t x := by
  intro s t hst
  change KTime U t x ≤ minimumCost List.length (fun p ↦ U.evalSteps p (s x.length) = some x)
  exact le_iInf fun p ↦ KTime_le_of_evalSteps (U.evalSteps_mono p.property (hst x.length))

private theorem levinCost_attained (U : Code k) (input : List Bool → List Bool) (x : List Bool)
    (h : ∃ p, U.toTM.Computes (input p) x) :
    ∃ p n, 0 < n ∧ U.evalSteps (input p) n = some x ∧
      levinCost U input x = ((p.length + Nat.clog 2 n : ℕ) : ℕ∞) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨n, hn⟩ := (U.computes_iff_exists_evalSteps _ _).mp hp
  obtain ⟨⟨q, m⟩, hqm, hmin⟩ := minimumCost_attained
    (cost := fun pt : List Bool × ℕ ↦ pt.1.length + Nat.clog 2 pt.2)
    (ok := fun pt ↦ 0 < pt.2 ∧ U.evalSteps (input pt.1) pt.2 = some x)
    ⟨(p, n + 1), Nat.zero_lt_succ n, U.evalSteps_mono hn (Nat.le_succ n)⟩
  exact ⟨q, m, hqm.1, hqm.2, hmin⟩

/-- **Attainment of Levin complexity on reachable outputs.** Suppose a finite deterministic binary
multitape machine $U$ eventually halts with a binary string $x$ on some binary program. Then
there is a binary program $p$ and a positive integer $\tau$ such that $U$ on $p$ halts with
$x$ within $\tau$ transitions and $Kt_U(x)=|p|+\lceil\log_2\tau\rceil$.

Source: Derived here.
-/
theorem Kt_attained (U : Code k) (x : List Bool) (h : ∃ p, U.toTM.Computes p x) :
    ∃ p n, 0 < n ∧ U.evalSteps p n = some x ∧
      Kt U x = ((p.length + Nat.clog 2 n : ℕ) : ℕ∞) :=
  levinCost_attained U id x h

/-- **Attainment of conditional Levin complexity.** Fix a finite deterministic binary multitape
machine $U$, binary output $x$ and binary auxiliary input $y$. If $U$ halts with output $x$
on some program $p$ framed as $1^{|p|}0py$, there are a binary program $q$ and a positive
integer $\tau$ such that $U$ on $1^{|q|}0qy$ halts with $x$ within $\tau$ transitions and
$Kt_U(x\mid y)=|q|+\lceil\log_2\tau\rceil$.

Source: Derived here.
-/
theorem KtCond_attained (U : Code k) (x y : List Bool)
    (h : ∃ p, U.toTM.Computes (pairDescribe p y) x) :
    ∃ p n, 0 < n ∧ U.evalSteps (pairDescribe p y) n = some x ∧
      KtCond U x y = ((p.length + Nat.clog 2 n : ℕ) : ℕ∞) :=
  levinCost_attained U (fun p ↦ pairDescribe p y) x h

/-- **A positive-clock program bounds Levin complexity.** Let $U$ be a finite deterministic binary
multitape machine, let $p,x$ be binary strings, and let $\tau$ be a positive integer. If $U$
on $p$ halts with $x$ within $\tau$ transitions, then $Kt_U(x)\le |p|+\lceil\log_2\tau\rceil$.

Source: Derived here.
-/
theorem Kt_le_of_evalSteps {U : Code k} {x p : List Bool} {n : ℕ}
    (hn : 0 < n) (h : U.evalSteps p n = some x) :
    Kt U x ≤ ((p.length + Nat.clog 2 n : ℕ) : ℕ∞) :=
  minimumCost_le (cost := fun pt : List Bool × ℕ ↦ pt.1.length + Nat.clog 2 pt.2)
    (ok := fun pt ↦ 0 < pt.2 ∧ U.evalSteps pt.1 pt.2 = some x) (a := (p, n)) ⟨hn, h⟩

/-- **A program bounds conditional time-bounded complexity.** Let $U$ be a finite deterministic
binary multitape machine, $t:\mathbb{N}\to\mathbb{N}$ a clock function, and $p,x,y$ binary
strings. If $U$ on $1^{|p|}0py$ halts with $x$ within $t(|x|)$ transitions, then
$K_U^t(x\mid y)\le |p|$.

Source: Derived here.
-/
theorem KTimeCond_le_of_evalSteps {U : Code k} {t : ℕ → ℕ} {x y p : List Bool}
    (h : U.evalSteps (pairDescribe p y) (t x.length) = some x) :
    KTimeCond U t x y ≤ (p.length : ℕ∞) :=
  minimumCost_le h

/-- **A positive-clock program bounds conditional Levin complexity.** Let $U$ be a finite
deterministic binary multitape machine, $p,x,y$ binary strings, and $\tau$ a positive integer.
If $U$ on $1^{|p|}0py$ halts with $x$ within $\tau$ transitions, then
$Kt_U(x\mid y)\le |p|+\lceil\log_2\tau\rceil$.

Source: Derived here.
-/
theorem KtCond_le_of_evalSteps {U : Code k} {x y p : List Bool} {n : ℕ}
    (hn : 0 < n) (h : U.evalSteps (pairDescribe p y) n = some x) :
    KtCond U x y ≤ ((p.length + Nat.clog 2 n : ℕ) : ℕ∞) :=
  minimumCost_le (cost := fun pt : List Bool × ℕ ↦ pt.1.length + Nat.clog 2 pt.2)
    (ok := fun pt ↦ 0 < pt.2 ∧ U.evalSteps (pairDescribe pt.1 y) pt.2 = some x)
    (a := (p, n)) ⟨hn, h⟩

/-- **The unbounded minimum is at most the bounded minimum.** For every finite deterministic
binary multitape machine $U$, clock function $t:\mathbb{N}\to\mathbb{N}$ and binary string
$x$, the unbounded program-length minimum $K_U(x)$ is at most $K_U^t(x)$, in the extended
natural numbers.

Source: Derived here.
-/
theorem KU_le_KTime (U : Code k) (t : ℕ → ℕ) (x : List Bool) : KU U x ≤ KTime U t x := by
  change KU U x ≤ minimumCost List.length (fun p ↦ U.evalSteps p (t x.length) = some x)
  exact le_iInf fun p ↦ minimumCost_le
    ((U.computes_iff_exists_evalSteps _ _).mpr ⟨_, p.property⟩)

/-- **The unbounded minimum is at most Levin complexity.** For every finite deterministic binary
multitape machine $U$ and binary string $x$, the unbounded program-length minimum $K_U(x)$
is at most $Kt_U(x)$, in the extended natural numbers.

Source: Derived here.
-/
theorem KU_le_Kt (U : Code k) (x : List Bool) : KU U x ≤ Kt U x := by
  change KU U x ≤ minimumCost (fun pt : List Bool × ℕ ↦ pt.1.length + Nat.clog 2 pt.2)
    (fun pt ↦ 0 < pt.2 ∧ U.evalSteps pt.1 pt.2 = some x)
  refine le_iInf fun pt ↦ le_trans (minimumCost_le (a := pt.val.1) ?_) ?_
  · exact (U.computes_iff_exists_evalSteps _ _).mpr ⟨_, pt.property.2⟩
  · exact_mod_cast Nat.le_add_right pt.val.1.length (Nat.clog 2 pt.val.2)

private def evalUnbounded (U : Code k) (p : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (U.evalSteps p)

private theorem mem_evalUnbounded_iff (U : Code k) (p x : List Bool) :
    x ∈ evalUnbounded U p ↔ U.toTM.Computes p x := by
  rw [evalUnbounded, Nat.rfindOpt_mono (fun hmn h ↦ U.evalSteps_mono h hmn),
    U.computes_iff_exists_evalSteps]
  rfl

private theorem partrec_evalUnbounded (U : Code k) : Partrec (evalUnbounded U) :=
  Partrec.rfindOpt (Code.primrec_evalSteps.comp ((Primrec.const U).pair Primrec.id)).to_comp

/-- **Universal description complexity versus a fixed machine.** For a finite deterministic binary
multitape machine $U$, there is a natural number $c$ such that $K(x)\le K_U(x)+c$ for every
binary string $x$. Here $K$ is the unbounded Kolmogorov complexity of the universal
partial-recursive description method and $K_U$ is the unbounded program-length minimum for $U$.
The inequality uses the extended natural numbers.

Source: Derived here from the additive optimality of the universal description method.
-/
theorem exists_K_le_KU_add (U : Code k) :
    ∃ c : ℕ, ∀ x : List Bool, (K x : ℕ∞) ≤ KU U x + c := by
  obtain ⟨c, hc⟩ := exists_K_le_of_partrec (partrec_evalUnbounded U)
  refine ⟨c, fun x ↦ ?_⟩
  by_cases h : ∃ p, U.toTM.Computes p x
  · obtain ⟨p, hp, heq⟩ := minimumCost_attained (cost := List.length) h
    have hku : KU U x = (p.length : ℕ∞) := heq
    rw [hku]
    exact_mod_cast hc x p ((mem_evalUnbounded_iff U p x).mpr hp)
  · have heq : KU U x = ⊤ := minimumCost_eq_top_iff.mpr h
    simp [heq]

/-- **Universal description complexity versus both clocked measures.** For a finite deterministic
binary multitape machine $U$, there is a natural number $c$ such that for every binary string
$x$ and every clock function $t:\mathbb{N}\to\mathbb{N}$, $K(x)\le K_U^t(x)+c$ and
$K(x)\le Kt_U(x)+c$, in the extended natural numbers. Here $K$ is the unbounded Kolmogorov
complexity of the universal partial-recursive description method.

Source: Derived here.
-/
theorem exists_K_le_KTime_and_Kt_add (U : Code k) :
    ∃ c : ℕ, (∀ (t : ℕ → ℕ) (x : List Bool), (K x : ℕ∞) ≤ KTime U t x + c) ∧
      (∀ x : List Bool, (K x : ℕ∞) ≤ Kt U x + c) := by
  obtain ⟨c, hc⟩ := exists_K_le_KU_add U
  exact ⟨c, fun t x ↦ (hc x).trans (add_le_add_left (KU_le_KTime U t x) _),
    fun x ↦ (hc x).trans (add_le_add_left (KU_le_Kt U x) _)⟩

/-- **Universality by fixed program prefixes.** A finite deterministic binary multitape machine $U$
is universal by program prefixes if for every finite deterministic binary multitape machine $M$
with any finite number of work tapes, there is a binary tag $q$ depending only on $M$ such that
for all binary strings $p,x$, $U$ on $qp$ eventually halts with $x$ if and only if $M$ on $p$
does. There is no prescribed simulation clock in the condition.

Source: The fixed-prefix convention is specified here.
-/
def Universal (U : Code k) : Prop :=
  ∀ (l : ℕ) (M : Code l), ∃ tag : List Bool, ∀ p x : List Bool,
    U.toTM.Computes (tag ++ p) x ↔ M.toTM.Computes p x

/-- **Literal programs with fixed linear-clock constants.** For a finite deterministic binary
multitape machine $U$ and natural numbers $a,b,d$, this property says that every binary string
$x$ has a binary program $p$ with $|p|\le |x|+d$ on which $U$ halts with output $x$ within
$a|x|+b$ transitions.

Source: Defined here.
-/
def HasLinearLiteralPrograms (U : Code k) (a b d : ℕ) : Prop :=
  ∀ x : List Bool, ∃ p : List Bool,
    p.length ≤ x.length + d ∧ U.evalSteps p (a * x.length + b) = some x

/-- **A length bound from fixed literal-program constants.** Let $U$ be a finite deterministic
binary multitape machine and $a,b,d$ natural numbers. Suppose each binary string $w$ has a
binary program of length at most $|w|+d$ on which $U$ halts with $w$ within $a|w|+b$ transitions.
For a clock function $t:\mathbb{N}\to\mathbb{N}$ and a binary string $x$, if
$t(|x|)\ge a|x|+b$ then $K_U^t(x)\le |x|+d$, for the same $a,b,d$.

Source: Derived here.
-/
theorem KTime_le_length_add {U : Code k} {a b d : ℕ} (h : HasLinearLiteralPrograms U a b d)
    {t : ℕ → ℕ} {x : List Bool} (ht : a * x.length + b ≤ t x.length) :
    KTime U t x ≤ ((x.length + d : ℕ) : ℕ∞) := by
  obtain ⟨p, hp, hrun⟩ := h x
  exact (KTime_le_of_evalSteps (U.evalSteps_mono hrun ht)).trans (by exact_mod_cast hp)

private def copyCode : Code 0 :=
  ⟨[((0, some false, Fin.elim0), ⟨2, Fin.elim0, some false, some 0⟩),
    ((0, some true, Fin.elim0), ⟨2, Fin.elim0, some true, some 0⟩)]⟩

private theorem copyCode_act (a : Option Bool) (w : Fin 0 → Option Bool) :
    copyCode.act 0 a w =
      match a with
      | none => CodeAction.halt
      | some b => ⟨2, Fin.elim0, some b, some 0⟩ := by
  have hw : w = Fin.elim0 := by
    funext i
    exact i.elim0
  subst w
  rcases a with _ | (_ | _) <;> rfl

private theorem copyCode_run (x : List Bool) (n : ℕ) (hn : n ≤ x.length) :
    let c := (Code.Config.step copyCode x)^[n] Code.Config.init
    c.state = some 0 ∧ c.inputPos = n + 1 ∧ c.output = x.take n := by
  induction n with
  | zero => simp [Code.Config.init]
  | succ n ih =>
    have hlt : n < x.length := hn
    obtain ⟨hs, hp, ho⟩ := ih (Nat.le_of_lt hlt)
    dsimp only
    rw [Function.iterate_succ_apply']
    simp only [Code.Config.step, hs, copyCode_act, hp, Code.Config.inputSym, Nat.succ_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel, List.getElem?_eq_getElem hlt, Code.Config.apply, ho]
    refine ⟨trivial, ?_, ?_⟩
    · change min (n + 1 + 1) (x.length + 1) = n + 1 + 1
      exact min_eq_left (by omega)
    · change x.take n ++ [x[n]'hlt] = x.take (n + 1)
      exact (List.take_succ_eq_append_getElem hlt).symm

private theorem copyCode_evalSteps (x : List Bool) :
    copyCode.evalSteps x (x.length + 1) = some x := by
  obtain ⟨hs, hp, ho⟩ := copyCode_run x x.length le_rfl
  unfold Code.evalSteps
  rw [Function.iterate_succ_apply']
  simp [Code.Config.step, hs, copyCode_act, hp, Code.Config.inputSym, Code.Config.apply,
    CodeAction.halt, ho]

/-- **A finite literal printer.** There exists a finite deterministic binary multitape machine
with no work tapes that, on every binary input $x$, halts with output $x$ within $|x|+1$
transitions.

Source: Constructed here.
-/
theorem exists_literalPrinter : ∃ M : Code 0, ∀ x : List Bool,
    M.evalSteps x (x.length + 1) = some x :=
  ⟨copyCode, copyCode_evalSteps⟩

/-- **Every string has a program on a prefix-universal machine.** For a finite deterministic binary
multitape machine $U$ universal by fixed program prefixes and every binary string $x$, there is
a binary program on which $U$ eventually halts with output $x$.

Source: Derived here.
-/
theorem Universal.reachable {U : Code k} (h : Universal U) (x : List Bool) :
    ∃ p, U.toTM.Computes p x := by
  obtain ⟨tag, hp⟩ := h 0 copyCode
  exact ⟨tag ++ x, (hp x x).mpr
    ((copyCode.computes_iff_exists_evalSteps x x).mpr ⟨x.length + 1, copyCode_evalSteps x⟩)⟩

/-- **Attainment of Levin complexity for prefix-universal machines.** Let $U$ be a finite
deterministic binary multitape machine universal by fixed program prefixes. For every binary
string $x$, there are a binary program $p$ and a positive integer $\tau$ such that $U$ on $p$
halts with output $x$ within $\tau$ transitions and $Kt_U(x)=|p|+\lceil\log_2\tau\rceil$.

Source: Derived here.
-/
theorem Universal.Kt_attained {U : Code k} (h : Universal U) (x : List Bool) :
    ∃ p n, 0 < n ∧ U.evalSteps p n = some x ∧
      Kt U x = ((p.length + Nat.clog 2 n : ℕ) : ℕ∞) :=
  Cslib.Kolmogorov.Kt_attained U x (h.reachable x)

end Cslib.Kolmogorov
