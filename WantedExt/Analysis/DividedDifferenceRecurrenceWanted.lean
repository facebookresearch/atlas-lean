/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Polynomial.DividedDifferences

namespace Lagrange

/-- **Recursion for divided differences.** For distinct real nodes $x_0,\dots,x_{m+1}$
and any real function $f$, with divided-difference order $n = m + 1 \ge 1$,
$f[x_0,\dots,x_{m+1}] =
(f[x_1,\dots,x_{m+1}] - f[x_0,\dots,x_m])/(x_{m+1}-x_0)$.
The nodes need not be ordered, and no regularity of $f$ is required.

See D. Levy, *Introduction to Numerical Analysis*, lecture notes, University of Maryland,
4 January 2021, §3.6, Lemma 3.7 and its proof.
<https://www.math.umd.edu/~dlevy/resources/notes.pdf> -/
theorem_wanted dividedDifferences_recurrence {m : ℕ} (x : Fin (m + 2) → ℝ)
    (hx : Function.Injective x) (f : ℝ → ℝ) :
    (dividedDifferences x hx f).val (Fin.last (m + 1)) =
      ((dividedDifferences (x ∘ Fin.succ) (hx.comp (Fin.succEmb (m + 1)).injective) f).val
          (Fin.last m) -
        (dividedDifferences (x ∘ Fin.castSucc)
          (hx.comp (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)).injective) f).val (Fin.last m)) /
        (x (Fin.last (m + 1)) - x 0)

end Lagrange
