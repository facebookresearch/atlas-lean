# Sharp first and second increments at the high-frequency Sobolev endpoint

Let $n\ge1$ and use the unitary angular Fourier transform on $\mathbb R^n$, with inverse prefactor $(2\pi)^{-n/2}$. Consider complex $L^2$ functions with $\widehat f=0$ on $|\xi|<1$ and finite norm $\|f\|_*^2=\int_{|\xi|\ge1}|\xi|^{n+2}|\widehat f(\xi)|^2\,d\xi$. Use their continuous representatives. For a unit vector $e$ and $h>0$, let $M_1(h)$ and $M_2(h)$ be the supremums over $\|f\|_*\le1$ of the respective uniform norms of $f(x+he)-f(x)$ and $f(x+he)-2f(x)+f(x-he)$. Writing $C_n=|S^{n-1}|/[n(2\pi)^n]$, one has

$$
 M_1(h)^2=C_n h^2\log(1/h)+O(h^2),\qquad
 \lim_{h\downarrow0}\frac{M_2(h)^2}{h^2}=4C_n\log 2.
$$

The second increment obeys $M_2(h)\le 2\sqrt{C_n\log 2}\,h$ at every step size, with optimal constant. But the first increment has no uniform Lipschitz bound on this ball, and some individual functions in the space are not Lipschitz. These are statements about operator norms; for each fixed $f$ its second uniform increment is actually $o(h)$.

## Depends on

- [Homogeneous Sobolev seminorm for the high-frequency sup-norm bound](dot-hseminorm.md): the norm here is the $n$-dimensional angular-frequency version at order $s=n/2+1$. The unit ball about zero is omitted in frequency, so there is no issue at the origin.
- [Fourier Inv eq integral](../../harmonic-analysis/fourier-transform/restriction-and-smoothing/fourier-inv-eq-integral.md): Fourier inversion introduces $(2\pi)^{-n/2}$ in the chosen unitary angular convention. The inverse integral converges absolutely by Cauchy–Schwarz because $|\xi|^{-(n+2)}$ is integrable on $|\xi|\ge1$.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for an increment multiplier $m(\xi)$ its squared evaluation norm is $(2\pi)^{-n}\int_{|\xi|\ge1}|m(\xi)|^2|\xi|^{-n-2}\,d\xi$. Equality at $x=0$ is realized by normalizing $\widehat f=1_{|\xi|\ge1}\overline m\,|\xi|^{-n-2}$, and other $x$ only change a unit phase. In polar coordinates the radial weight is $dr/r^3$. Put $a=e\cdot\omega$ and $L(u)=2-2\cos u$. For the first difference $|m|^2=L(hra)$. On $1\le r\le1/h$ insert $L(hra)=(hra)^2+O((hr)^4)$: the error integrates to $O(h^2)$ there and the bounded tail beyond $1/h$ is also $O(h^2)$. The leading coefficient is the angular integral of $a^2$, namely $|S^{n-1}|/n$ by rotation and the sum of the squared coordinates.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for the centered second difference $|m|^2=4L(u)-L(2u)$ at $u=hra$. In the second radial integral change $r$ to $2r$. All frequencies above radius two cancel, leaving exactly $4\int_1^2 L(hra)\,dr/r^3$ for each direction. Since $0\le L(hra)/h^2\le r^2a^2$ with limit $r^2a^2$, integration gives the uniform bound and its limiting constant. For a fixed $f$, first cut off its Fourier transform at finite radius. The cutoff has bounded second directional derivatives and hence second increment $O(h^2)$. The remainder is arbitrarily small in the given norm, so its second increment divided by $h$ is uniformly arbitrarily small.
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md): the normed space is complete by its weighted $L^2$ Fourier description. At $x=0$ the norms of the first-difference quotients for $h=1/j$ grow like $\sqrt{C_n\log j}$. If every individual function were Lipschitz, these continuous linear functionals would be pointwise bounded. Uniform boundedness gives a contradiction.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=208), AMS Graduate Studies in Mathematics 157 (2014), §7.2, Lemma 7.15 (Morrey inequality), (7.27) and its proof, printed pp. 196–197. Teschl treats $0<\gamma<1$ by applying Fourier inversion and Cauchy–Schwarz to the increment multiplier. Here the endpoint $\gamma=1$ is treated in the stated high-frequency norm: the sharp logarithmic loss, the exact second-increment constant and the individual versus uniform distinction are deductions.
