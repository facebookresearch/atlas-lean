# A spectral gap for weighted Gauss branches

Measure distance on $I=[0,1]$ by $d(x,y)=|\log(1+x)-\log(1+y)|$. The first inverse branch has Euclidean derivative of magnitude one at zero, yet even this branch contracts in $d$. The contraction leaves room to absorb the variation of its Jacobian. This is why a single cone works for many choices of digit weights, even if only one digit has positive weight.

## Expansion

- For a bounded real sequence $s=(s_k)_{k\ge1}$ with $s_k\ge0$, define $L_s f(y)=\sum_{k\ge1}s_k j_k(y)f(b_k(y))$, where $b_k(y)=1/(k+y)$ and $j_k(y)=(k+y)^{-2}$. Use the complex Banach space $X=\mathrm{Lip}(I,d;\mathbb C)$ with norm $\|f\|_\infty+[f]_d$, where $[f]_d=\sup_{x\ne y}|f(x)-f(y)|/d(x,y)$.
- The series converges absolutely in $X$ and defines a bounded linear operator. In Euclidean distance the seminorm of the $k$th summand is at most $s_k(k^{-4}[f]_{\rm Eucl}+2k^{-3}\|f\|_\infty)$, and its supremum norm at most $s_k k^{-2}\|f\|_\infty$. The two metrics are equivalent with $|x-y|/2\le d(x,y)\le |x-y|$. In particular the sum of the Jacobian variation bounds uses $2\zeta(3)$.
- In the log coordinate each $b_k$ is $1/2$-Lipschitz and $[\log j_k]_d\le2$: the two derivative magnitudes in that coordinate are $(1+y)/[(k+y)(k+y+1)]$ for $\log(1+b_k(y))$ and $2(1+y)/(k+y)$ for $\log j_k(y)$.
- In the real subspace put $K_a=\{u:0\le u(x)\le e^{ad(x,y)}u(y)\ \forall x,y\}$ for $a>0$. For $s\ne0$, $L_s$ sends $K_a\setminus\{0\}$ into $K_{2+a/2}\setminus\{0\}$: a nonzero cone member has positive minimum, and one positive coefficient suffices. In particular $K_5$ narrows to $K_{9/2}$.
- $K_5$ is closed, pointed and normal in the **full Lipschitz norm**, and every nonzero $u\in K_{9/2}$ is interior to $K_5$. Indeed $\|v\|_X\le C v(0)$ on $K_5$ by the cone inequalities. The margin $e^{5d}u(y)-u(x)$ is at least $(\min u)d/2$ for $d=d(x,y)$, whereas a perturbation costs at most $C\|v\|_X d$ in that inequality.
- In the order $u\preceq v\iff v-u\in K_5$, write $M(u/v)=\inf\{t>0:u\preceq tv\}$. For nonzero $u,v\in K_{9/2}$ one has $M(u/v)\le19\sup(u/v)$: in each pairwise cone inequality the extra factor is bounded by $(1-e^{-9.5d})/(1-e^{-0.5d})\le19$ for $d>0$. Exchanging $u,v$ and using $\operatorname{diam}(I,d)=\log 2$ bounds the Hilbert distance $\log[M(u/v)M(v/u)]$ by $D=2\log19+9\log2$.
- For $s\ne0$, the unique normalised eigenray in $K_5$ has representative $h_s(0)=1$, with $L_s h_s=\lambda_s h_s$, $\lambda_s>0$. Indeed cone iterates never vanish there on nonzero inputs, and Birkhoff contraction on comparable rays has factor at most $q=\tanh(D/4)=(19\,2^{9/2}-1)/(19\,2^{9/2}+1)$.
- The normalised powers $(L_s/\lambda_s)^n$ for $s\ne0$ converge in operator norm on $X$ to $f\mapsto\ell_s(f)h_s$, with $\ell_s(h_s)=1$ and $L_s^*\ell_s=\lambda_s\ell_s$ (Banach dual). The functional is nonnegative on pointwise nonnegative inputs by positivity of every power. Thus $\lambda_s$ is algebraically simple and every other spectral value $z$ satisfies $|z|\le q\lambda_s$. This bounds the remaining spectrum; it does not identify a second eigenvalue.

To pass from rays to the last statement, order real functions between multiples of $h_s$. Its interiority and normality make the order-unit norm equivalent to the Lipschitz norm. If $[l,u]$ is the tight interval of coefficients bracketing $v$, the Hilbert distance from $h_s+tv$ to $h_s$ is $\log((1+tu)/(1+tl))$ for small $t>0$. Divide contraction by $t$ and let $t$ decrease to zero: $L_s/\lambda_s$ shrinks the width $u-l$ by a factor at most $q$. Successive intervals nest, since the operator fixes $h_s$ and preserves the order. Their common limit defines $\ell_s(v)$; the error in order-unit norm is at most $q^n(u-l)$. Apply this to the real and imaginary parts, then take the spectral radius on $\ker\ell_s$.

## Depends on

- [Inverse intervals and distortion](inverse-intervals.md) (the inverse branches).
- [Unweighted inverse-series terms](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-wirsing-operator/gkw-term.md) (the digit $k$ corresponds to term index $k-1$).

## Proof depends on

The shared cone inputs are Birkhoff’s contraction theorem for the Hilbert metric and the normal-cone eigenvector theorem (Lemmens–Nussbaum, Theorems 2.9 and 2.11 below). The second applies to $K_5$ because $L_s$ is continuous, has finite image diameter and does not kill a nonzero cone member on either of its first two iterates. Neither general theorem requires a new Gauss-specific version.

- [Spectral radius from norms of powers](../../../Analysis/operator-algebras/spectral-radius-formula.md)

## Sources

- Orsay, *Dynamical Systems 2026*, [TD 04, problem sheet](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD04_2026.pdf), p. 2, Gauss problems 1–3; [TD 4, worked sheet](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD04_2026_corr.pdf), pp. 3–6, especially (0.1) on p. 5. The derivative of $j_k$ gives $2k^{-3}$ as a Euclidean bound, rather than the summable coefficient implicit in the printed $2\zeta(5)$ on p. 4.
- Bas Lemmens and Roger Nussbaum, [*Birkhoff’s version of Hilbert’s metric and its applications in analysis*](https://arxiv.org/pdf/1304.7921v1), §2.1, pp. 9–10, Theorems 2.9 and 2.11 (projective contraction and the cone eigenvector).
