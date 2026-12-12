# A uniform lower bound for the Gaussian phase on the cutoff annulus

In the graph coordinates of the Baouendi–Trèves approximation proof, write

$$z(x,s)=x+i\varphi(x,s),\qquad \varphi(x,s)=(s,\psi(x,s)),$$

where $x\in\mathbb R^n$, $s\in\mathbb R^{n-1}$ and $\psi$ is real and smooth on a neighborhood of the block $\|x\|\le r$, $\|s\|\le d$. All real vector norms are Euclidean. Take positive $r,d$ so that throughout the block $\|D_x\varphi\|\le 1/4$ and $\|D_s\varphi\|\le A$ with $32Ad\le r$, using operator norms. For $v\in\mathbb C^n$ set $Q(v)=\sum_{j=1}^n v_j^2$; these are ordinary complex squares, without conjugation.

Choose an evaluation point $w=z(\tilde x,\tilde s)$ with $\|\tilde x\|\le r/4$, $\|\tilde s\|\le d$. On the part of the integration cylinder where the cutoff can vary, write $s=t y'$ with $0\le t\le1$, $\|y'\|\le d$, and take $r/2\le\|x\|\le r$. Then

$$\operatorname{Re} Q\bigl(w-z(x,s)\bigr)\ \ge\ r^2/64.$$

The same lower bound works for every such $w$ and every choice of the cylinder parameter $y'$.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the coordinate function is smooth on a neighborhood of the block, including its boundary.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): $D_x\varphi$ and $D_s\varphi$ differentiate separately in the two real vector arguments. A bound $B$ on either operator norm means $\|Lv\|\le B\|v\|$ for every direction $v$.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the real norms give the two radii and the separation between the real coordinates.

## Proof depends on

- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): vary $x$ and then $s$ along straight segments in their respective balls. Apply the scalar mean value theorem on $[0,1]$ to the dot product of each segment image under $\varphi$ with a fixed real unit vector.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the absolute value of each scalar derivative is bounded by the corresponding derivative bound times the segment length. Taking the unit vector in the direction of the total change (unless that change is zero) and adding gives $\|\varphi(\tilde x,\tilde s)-\varphi(x,s)\|\le u/4+2Ad$, where $u=\|\tilde x-x\|$. Here $u\ge r/4$, while $2Ad\le r/16\le u/4$. The imaginary displacement thus has norm at most $u/2$. Expanding the complex squares, the real part of $Q$ is $u^2$ minus the squared norm of that displacement, which gives the stated lower bound.

## Related results

- [The cutoff error when moving a Gaussian slice](the-cutoff-error-when-moving-a-gaussian-slice.md), where this estimate bounds the integrand.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=123), v4.5 (December 9, 2026), §3.3, graph coordinates and cutoff in the proof of Theorem 3.3.1, pp. 120–121; proof of Claim 3.3.6, pp. 122–123, especially the displayed real-part bound on p. 123. This is the estimate on the cutoff region, not the Gaussian normalization in Lemma 3.3.4 or the same-slice limit in Claim 3.3.7.
