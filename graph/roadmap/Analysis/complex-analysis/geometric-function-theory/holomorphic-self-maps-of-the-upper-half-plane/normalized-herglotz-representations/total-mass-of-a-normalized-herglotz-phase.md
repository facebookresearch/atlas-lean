# The total mass of a normalized Herglotz function and its boundary phase

Let $F$ be a holomorphic map from the open upper half-plane to itself. Write $C_\nu(z)=\int_{\mathbb R}(t-z)^{-1}\,d\nu(t)$ for the Cauchy transform of a finite positive measure. The following representations are equivalent:

- $F(z)=1+C_\mu(z)$ for a finite positive Borel measure $\mu$ on $\mathbb R$.
- $F(z)=\exp(C_{\xi\,dt}(z))$ for an integrable measurable function $\xi:\mathbb R\to[0,1]$.

In the second representation $\xi(t)=\lim_{y\downarrow0}\operatorname{Arg}F(t+iy)/\pi$ for Lebesgue-almost every $t$. The two total masses agree:

$$
\mu(\mathbb R)=\int_{\mathbb R}\xi(t)\,dt.
$$

## Depends on

- [Principal argument](../../../../special-functions/elementary-transcendental-functions/the-principal-logarithm-of-a-product/principal-argument.md): taking the argument before the boundary limit gives a density between zero and one. This is a density for the logarithm, not for $F$ itself.
- [Principal logarithm](../../../../special-functions/elementary-transcendental-functions/the-principal-logarithm-of-a-product/principal-logarithm.md): the branch $H=\operatorname{Log}F$ has imaginary part between zero and $\pi$. In the exponential representation the integral $C_{\xi\,dt}$ is this branch: its imaginary part is the integral of $y/((t-x)^2+y^2)$ against $\xi(t)\,dt$, hence lies in $[0,\pi]$. The strict half-plane hypothesis excludes the endpoints, since their exponentials are real.

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for finite $\nu$, $yC_\nu(iy)\to i\nu(\mathbb R)$, since $y/(t-iy)\to i$ and its modulus is at most one. If $F=1+C_\mu$, it follows from $\operatorname{Log}(1+w)=w+O(|w|^2)$ near zero that $H(iy)\to0$ and $yH(iy)\to i\mu(\mathbb R)$. Conversely, starting from $H=C_{\xi\,dt}$ gives $F(iy)\to1$ and $y(F(iy)-1)\to i\int\xi$ by the expansion of $\exp w$ at zero.
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): for a Herglotz function $G$ with slope $b\ge0$ and representing measure $\nu$, the additive representation gives $y\operatorname{Im}G(iy)=by^2+\int y^2/(t^2+y^2)\,d\nu(t)$. As $y\uparrow\infty$ the integrand increases to one. A finite limit therefore forces $b=0$ and equals $\nu(\mathbb R)$. With finite mass the regularizing subtraction is just a real constant, so $G=G(i\infty)+C_\nu$, where $G(i\infty)=\lim_{y\to\infty}G(iy)$. Forward, apply this to $G=H$, whose measure is $\xi(t)\,dt$ by the boundary-phase representation: the constant is zero and the phase mass is $\mu(\mathbb R)$. In reverse apply it to $G=F$: the constant is one and the mass of its measure is $\int\xi$. The phase identification in this direction also follows by uniqueness of the representing measure of $H$ in the boundary-phase representation.

## Expansion

Attach the additive Herglotz representation (Teschl, §3.4, Theorem 3.20, pp. 121–122) and the exponential representation by the boundary phase (Problem 3.33, p. 129), which identify the measures for $F$ and its principal logarithm.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=141), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, Problem 3.34, printed p. 129. The equivalence and the equality of total masses are posed as an exercise in Problem 3.34, printed p. 129. Problem 3.33 on the same page gives the regularized exponential representation and defines its boundary phase; Theorem 3.20, (3.94)–(3.96), printed pp. 121–122, gives the additive representation.
