# Scaled cutoff commutator bounds the difference of smooth tail norms

**Lemma (Teschl, proof of Lemma 12.7, §12.3, p. 289).** Let $H_0=-\Delta$ on complex $L^2(\mathbb R^n)$ with domain $H^2(\mathbb R^n)$, and let $R=(H_0-zI)^{-1}$ for $z\in\rho(H_0)$, where $I$ is the identity and $\rho(H_0)$ is the resolvent set. Let $V$ be a real potential multiplier relatively bounded with respect to $H_0$ with bound less than one. Take a smooth $\phi:\mathbb R^n\to[0,1]$ that is zero for $|x|\le1/2$ and one for $|x|\ge1$. For $r>0$ let $\phi_r$ denote multiplication by $\phi(x/r)$, and set $\widetilde h_1(r)=\|VR\phi_r\|$ and $\widetilde h_2(r)=\|\phi_rVR\|$, using operator norms on $L^2$. There is a constant $C\ge0$, independent of $r$, such that for $r\ge1$,

$$
\big|\widetilde h_1(r)-\widetilde h_2(r)\big|\le\frac{C}{r}\,\widetilde h_1(r/2).
$$

**Proof.** Write $[A,B]=AB-BA$ and $B_r=[H_0,\phi_r]$ on $H^2(\mathbb R^n)$. The cutoff preserves $H^2$, and the product rule gives $B_ru=-(\Delta\phi_r)u-2\nabla\phi_r\cdot\nabla u$, using $\phi_r$ also for the cutoff function. The coefficients vanish outside $r/2\le |x|\le r$, where $\phi_{r/2}=1$, so $B_r=\phi_{r/2}B_r$. The supremum norms of the Laplacian and gradient coefficients scale as $r^{-2}$ and $r^{-1}$, respectively. Since $R$ is bounded from $L^2$ to $H^2$ by the closed graph theorem, $\|B_rR\|\le C/r$ for $r\ge1$. The inverse commutator identity and commutation of the two multipliers $V$ and $\phi_r$ give

$$
VR\phi_r-\phi_rVR=V[R,\phi_r]=-VR\phi_{r/2}B_rR.
$$

Taking norms and applying the reverse triangle inequality gives the stated bound. In particular, if the smooth input tail is integrable on $[1,\infty)$, so is the smooth output tail: on $[2,\infty)$ the additional term is integrable by the change of variables $s=r/2$ and the boundedness of $1/r$, and the norms are bounded on $[1,2]$.

## Depends on

- [Smooth cutoffs bracket the exterior resolvent tails](smooth-cutoffs-bracket-the-exterior-resolvent-tails.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=301), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.3, p. 289, the scaled-cutoff commutator estimate and forward implication in the proof of Lemma 12.7.
