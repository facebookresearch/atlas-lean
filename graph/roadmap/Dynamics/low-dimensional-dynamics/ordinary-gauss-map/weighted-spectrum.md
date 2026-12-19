# A spectral gap for weighted Gauss branches

Measure distance on $I=[0,1]$ by $d(x,y)=|\log(1+x)-\log(1+y)|$. The first inverse branch has Euclidean derivative of magnitude one at zero, yet even this branch contracts in $d$. The contraction leaves room to absorb the variation of its Jacobian. This is why a single cone works for many choices of digit weights, even if only one digit has positive weight.

## Expansion

- For a bounded real sequence $s=(s_k)_{k\ge1}$ with $s_k\ge0$, define $L_s f(y)=\sum_{k\ge1}s_k j_k(y)f(b_k(y))$, where $b_k(y)=1/(k+y)$ and $j_k(y)=(k+y)^{-2}$. Use the complex Banach space $X=\mathrm{Lip}(I,d;\mathbb C)$ with norm $\|f\|_\infty+[f]_d$, where $[f]_d=\sup_{x\ne y}|f(x)-f(y)|/d(x,y)$.

- The distances $d$ and Euclidean distance are bi-Lipschitz equivalent. The series converges absolutely in $X$ and defines a bounded linear operator.

- In the log coordinate each $b_k$ is $1/2$-Lipschitz and $[\log j_k]_d\le2$: the two derivative magnitudes in that coordinate are $(1+y)/[(k+y)(k+y+1)]$ for $\log(1+b_k(y))$ and $2(1+y)/(k+y)$ for $\log j_k(y)$.

- In the real subspace put $K_a=\{u:0\le u(x)\le e^{ad(x,y)}u(y)\ \forall x,y\}$ for $a>0$. The cone inclusion is $L_s(K_a)\subseteq K_{2+a/2}$. In particular $L_s$ maps $K_5$ into $K_{9/2}$.

- In the order $u\preceq v\iff v-u\in K_5$, write $M(u/v)=\inf\{t>0:u\preceq tv\}$. For nonzero $u,v\in K_{9/2}$ one has $M(u/v)\le19\sup(u/v)$: in each pairwise cone inequality the extra factor is bounded by $(1-e^{-9.5d})/(1-e^{-0.5d})\le19$ for $d>0$. Exchanging $u,v$ and using $\operatorname{diam}(I,d)=\log 2$ bounds the Hilbert distance $\log[M(u/v)M(v/u)]$ by $D=2\log19+9\log2$.

- For $s\ne0$, $L_s$ has a simple positive leading eigenvalue $\lambda_s$ on $X$. Every other spectral value $z$ satisfies $|z|\le q\lambda_s$, where $q=\tanh(D/4)=(19\,2^{9/2}-1)/(19\,2^{9/2}+1)<1$. This bounds the remaining spectrum; it identifies neither a second eigenvalue nor an exact rate for operator norms or correlations.

**Metric and summability checks.** The derivative of $y\mapsto\log(1+y)$ on $I$ lies between $1/2$ and $1$, so the mean-value theorem gives $|x-y|/2\le d(x,y)\le |x-y|$. The $k$th summand has supremum norm at most $s_k k^{-2}\|f\|_\infty$ and Euclidean Lipschitz seminorm at most $s_k(k^{-4}[f]_{\rm Eucl}+2k^{-3}\|f\|_\infty)$. These are summable for bounded weights. In the unweighted inverse series the term for digit $k$ has index $k-1$.

**Cone checks for the spectral proof.** The diameter is measured in the order of the wider cone: $\Delta(L_s)\le D$. Birkhoff’s projective contraction factor is $\tanh(\Delta(L_s)/4)\le q$. For the cone eigenvector theorem take $p=1$. The defining inequalities of $K_5$ are closed in the Lipschitz norm. They bound $\|u\|_X$ by a fixed multiple of $u(0)$ on $K_5$, so $0\preceq u\preceq v$ bounds $\|u\|_X$ by the same multiple of $\|v\|_X$. This is the required normality. The operator is bounded and one positive weight gives a strictly positive image for every nonzero cone member, also on the second iteration. These checks give the cone eigenray. The worked solution supplies the bound on the complex spectrum; a spectral radius controls the limiting $n$th root of power norms, not an estimate with that exact factor at each iterate.

## Depends on

- [Inverse intervals and distortion](inverse-intervals.md)
- [Unweighted inverse-series terms](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-wirsing-operator/gkw-term.md)

## Proof depends on

- [Spectral radius from norms of powers](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md)

## Sources

- Orsay, *Dynamical Systems 2026*, [TD 04, exercise sheet](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD04_2026.pdf), p. 2, Gauss problems 1–3; [worked solutions](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD04_2026_corr.pdf), pp. 3–6. Solution 1 uses scalar Lipschitz functions; on p. 4 the preceding $2/k$ times $1/k^2$ gives $2\zeta(3)$, not the printed $2\zeta(5)$. Solutions 2–3 give the cone inclusion, diameter bound (0.1) with $a=5$, $\sigma=9/10$, and the spectral gap on p. 6.
- Bas Lemmens and Roger Nussbaum, [*Birkhoff’s version of Hilbert’s metric and its applications in analysis*](https://arxiv.org/pdf/1304.7921v1), §2.1, Theorems 2.9 and 2.11, pp. 9–10 of this version: the general projective contraction and cone eigenvector theorems, respectively.
