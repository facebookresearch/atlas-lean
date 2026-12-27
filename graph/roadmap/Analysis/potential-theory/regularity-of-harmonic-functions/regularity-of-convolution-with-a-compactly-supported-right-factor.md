# Regularity of convolution with a compactly supported right factor

Let $K$ be a real- or complex-like field (a copy of $\mathbb R$ or $\mathbb C$), and let $G,E,E',F$ be normed $K$-vector spaces, with $F$ also a real normed space. Let $\mu$ be any measure on the Borel sets of $G$ and let $L:E\times E'\to F$ be a continuous $K$-bilinear map.

Fix $m\in\{0,1,2,\ldots\}\cup\{\infty\}$. Suppose that $f:G\to E$ is integrable with respect to $\mu$ on a neighbourhood of each point of $G$, and that $g:G\to E'$ is of class $C^m$ over $K$ with compact support. Then the convolution

$$
x\longmapsto \int_G L\bigl(f(t),g(x-t)\bigr)\,d\mu(t)
$$

is of class $C^m$ over $K$ on $G$. Here $C^0$ means continuous and $C^\infty$ means $C^k$ for every finite order $k$. The Bochner integral uses the real normed space structure of $F$ and is taken to be zero if $F$ is incomplete or the integrand is not integrable.

## Sources

- Mathlib, [`HasCompactSupport.contDiff_convolution_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Convolution.lean#L420 "HasCompactSupport.contDiff_convolution_right"), with [`MeasureTheory.convolution`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convolution.lean#L401 "MeasureTheory.convolution").
- Mathlib conventions: [`RCLike`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/RCLike/Basic.lean#L61 "RCLike"), [`MeasureTheory.LocallyIntegrable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LocallyIntegrable.lean#L244 "MeasureTheory.LocallyIntegrable") and [`MeasureTheory.integral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L157 "MeasureTheory.integral").
