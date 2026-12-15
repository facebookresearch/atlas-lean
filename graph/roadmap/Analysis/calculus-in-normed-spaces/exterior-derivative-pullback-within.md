# Exterior differentiation of a pullback within a set

Let $\mathbb K$ be a nontrivially normed field, and let $E,V,G$ be normed $\mathbb K$-vector spaces. Fix $n\in\mathbb N$ (including zero), sets $s\subseteq E$ and $t\subseteq V$, a map $f:E\to V$, and a field $\omega$ on $V$ whose value at each point is a continuous alternating $\mathbb K$-multilinear map $V^n\to G$. At $x\in E$ suppose that:

- $f(s)\subseteq t$, $s$ has unique differentials over $\mathbb K$, and $x\in s\cap\overline{\operatorname{int}(s)}$;
- $\omega$, as a map into the normed space of such alternating maps, is differentiable over $\mathbb K$ within $t$ at $f(x)$;
- $f$ is $C^r$ over $\mathbb K$ within $s$ at $x$, where $r$ is a differentiability order (finite, smooth, or analytic) and $r\geq\operatorname{minSmoothness}(\mathbb K,2)$. Here the threshold is $2$ when $\mathbb K$ admits a real- or complex-like field structure with the given norm, and the analytic order otherwise.

Write $D_s f(y)$ for the Fréchet derivative within $s$ at $y$, and $d_s,d_t$ for exterior differentiation within the indicated sets (the alternating sum formed from the respective within-set Fréchet derivatives). For an alternating map $A$ of degree $j$ and a continuous linear map $L$, write $A[L]$ for precomposition by $L$ in all $j$ slots. Define the field $P(y)=\omega(f(y))[D_s f(y)]$. Then, as continuous alternating $(n+1)$-linear maps $E^{n+1}\to G$,

$$
(d_s P)(x)=(d_t\omega)(f(x))[D_s f(x)].
$$

## Sources

Source: Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`extDerivWithin_pullback`, lines 240–246](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean#L240-L246), for the within-set identity with these field and differentiability hypotheses.

Source: Mathlib, same revision, [`minSmoothness`, lines 492–502](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Symmetric.lean#L492-L502), for the regularity order.

Source: R. Sjamaar, *Manifolds and Differential Forms*, revised edition, 2017, [Theorem 3.11, printed pp. 41–42 (PDF pp. 47–48)](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=47), for smooth maps between Euclidean open sets, not the arbitrary-field statement.
