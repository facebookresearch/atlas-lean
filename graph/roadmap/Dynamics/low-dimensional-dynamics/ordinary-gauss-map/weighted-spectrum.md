# A spectral gap for weighted Gauss branches

Measure distance on $I=[0,1]$ by $d(x,y)=|\log(1+x)-\log(1+y)|$. The first inverse branch has Euclidean derivative of magnitude one at zero, yet even this branch contracts in $d$. The contraction leaves room to absorb the variation of its Jacobian. This is why a single cone works for many choices of digit weights, even if only one digit has positive weight.

## Expansion

- Extend the real weighted transfer series to $X=\mathrm{Lip}(I,d;\mathbb C)$, with norm $\|f\|_X=\sup_{x\in I}|f(x)|+[f]_d$ and $[f]_d=\sup_{x\ne y}|f(x)-f(y)|/d(x,y)$. Use the derivative of $\log(1+y)$ to show $|x-y|/2\le d(x,y)\le|x-y|$. For the summand $s_kj_k(f\circ b_k)$, establish the supremum bound $s_k k^{-2}\|f\|_\infty$ and the Euclidean Lipschitz bound $s_k(k^{-4}[f]_{\mathrm{Eucl}}+2k^{-3}\|f\|_\infty)$, where $[f]_{\mathrm{Eucl}}$ uses $|x-y|$ in place of $d(x,y)$. Sum these bounds to obtain absolute convergence in $X$ and bounded linearity. For unit weights, digit $k$ corresponds to term index $k-1$ in the unweighted inverse series.

- In the coordinate $t=\log(1+y)$, verify that the derivative magnitudes of $\log(1+b_k(y))$ and $\log j_k(y)$ are $(1+y)/((k+y)(k+y+1))$ and $2(1+y)/(k+y)$, respectively. Deduce that each $b_k$ is $1/2$-Lipschitz for $d$ and $[\log j_k]_d\le2$.

- In the real subspace of $X$, identify $K_a=\{u:0\le u(x)\le e^{ad(x,y)}u(y)\text{ for all }x,y\in I\}$ with $K(a,1)$ for the metric $d$. With $M_0=2$, $c=1/2$, and weights $w_k=s_kj_k$, the abstract inclusion applies for $a>4$ once the branch and summability hypotheses hold and at least one weight is positive. In particular, it gives the inclusion from $K_5$ into $K_{9/2}$ for nonzero weights. Check the termwise inequality for the full range $a>0$ to obtain $L_s(K_a)\subseteq K_{2+a/2}$, including zero input and the all-zero weight sequence.

- Use the order $u\preceq v$ if $v-u\in K_5$, with $M(u/v)=\inf\{t>0:u\preceq tv\}$. Establish the finer comparison $M(u/v)\le19\sup_{x\in I}u(x)/v(x)$ for nonzero $u,v\in K_{9/2}$ by bounding $(1-e^{-9.5r})/(1-e^{-0.5r})\le19$ for $r=d(x,y)>0$. The abstract diameter estimate gives $D=2\log19+9\log2$ with $M_1=9/2$, $M_2=5$, and $\operatorname{diam}(I,d)=\log2$. Thus the projective diameter of the nonzero images is at most $D$, measured in the wider cone $K_5$ using the distance $\log[M(u/v)M(v/u)]$.

- Verify closedness and normality of $K_5$ in the real Lipschitz norm. In particular, bound $\|u\|_X$ on $K_5$ by a fixed multiple of $u(0)$, which gives the corresponding norm comparison when $0\preceq u\preceq v$. For $s\ne0$, check that one positive weight makes every nonzero cone member strictly positive after applying $L_s$, and again after applying $L_s^2$. With boundedness and the projective diameter bound, apply the cone eigenvector theorem with $p=1$ to obtain the positive eigenray and use Birkhoff’s contraction bound $\tanh(\Delta(L_s)/4)\le\tanh(D/4)$.

- Justify the passage from the cone contraction to the spectrum on $X$: for $s\ne0$, show that the positive leading eigenvalue $\lambda_s$ is simple and that every other spectral value $z$ obeys $|z|\le q\lambda_s$, where $q=\tanh(D/4)=(19\,2^{9/2}-1)/(19\,2^{9/2}+1)<1$. This is a bound on the remaining spectrum, not an identification of a second eigenvalue or an exact operator-norm or correlation rate. The spectral-radius formula controls the limiting $n$th root of the power norms, not a per-iterate estimate with that exact factor.

## Depends on


- [Inverse intervals and distortion](inverse-intervals.md)
- [Unweighted inverse-series terms](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-wirsing-operator/gkw-term.md)
- [The real weighted Gauss transfer series](weighted-gauss-transfer.md)

## Proof depends on


- [Spectral radius from norms of powers](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md)
- [The log-Hölder cone](log-holder-cone.md)
- [Projective diameter in a wider log-Hölder cone](log-holder-cone-diameter.md)
- [A positive transfer series narrows the log-Hölder cone](transfer-narrows-log-holder-cone.md)

## Sources

- Orsay, *Dynamical Systems 2026*, [TD 04, exercise sheet](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD04_2026.pdf), p. 2, Gauss problems 1–3; [worked solutions](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD04_2026_corr.pdf), pp. 3–6. Solution 1 uses scalar Lipschitz functions; on p. 4 the preceding $2/k$ times $1/k^2$ gives $2\zeta(3)$, not the printed $2\zeta(5)$. Solutions 2–3 give the cone inclusion, diameter bound (0.1) with $a=5$, $\sigma=9/10$, and the spectral gap on p. 6.
- Bas Lemmens and Roger Nussbaum, [*Birkhoff’s version of Hilbert’s metric and its applications in analysis*](https://arxiv.org/pdf/1304.7921v1), §2.1, Theorems 2.9 and 2.11, pp. 9–10 of this version: the general projective contraction and cone eigenvector theorems, respectively.
