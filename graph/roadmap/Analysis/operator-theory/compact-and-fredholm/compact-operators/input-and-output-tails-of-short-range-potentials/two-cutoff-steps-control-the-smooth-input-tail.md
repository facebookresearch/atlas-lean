# Two cutoff steps control the smooth input tail

**Lemma (Teschl, proof of Lemma 12.7, §12.3, p. 289).** Let $H_0=-\Delta$ on complex $L^2(\mathbb R^n)$ with domain $H^2(\mathbb R^n)$, let $R=(H_0-zI)^{-1}$ for $z$ in the resolvent set of $H_0$, and let $I$ be the identity. Let $V$ be a real potential multiplier relatively bounded with respect to $H_0$ with bound less than one. Choose a smooth $\phi:\mathbb R^n\to[0,1]$ that vanishes for $|x|\le1/2$ and equals one for $|x|\ge1$. For $r>0$ let $\phi_r$ be multiplication by $\phi(x/r)$, and write $\widetilde h_1(r)=\|VR\phi_r\|$ and $\widetilde h_2(r)=\|\phi_rVR\|$ for the corresponding operator norms on $L^2$. There is a constant $C\ge0$, independent of $r$, such that for $r\ge2$,

$$
\widetilde h_1(r)\le \widetilde h_2(r)+\frac{C}{r}\,\widetilde h_2(r/2)+\frac{2C^2}{r^2}\,\widetilde h_1(r/4).
$$

In particular, integrability of the smooth output tail on $[1,\infty)$ implies integrability of the smooth input tail there.

**Proof.** Apply the commutator bound first at $r$ to get $\widetilde h_1(r)\le\widetilde h_2(r)+(C/r)\widetilde h_1(r/2)$. Apply it again at $r/2\ge1$ to bound the input term on the right. The two factors are $C/r$ and $2C/r$, giving the displayed remainder. If $\widetilde h_2$ is integrable, the first two terms have finite integral on $[2,\infty)$, using $s=r/2$ for the second. The last term is bounded by $2C^2\|VR\|/r^2$, which is integrable on $[2,\infty)$ without any integrability assumption on the input tail. The input norm is also bounded on $[1,2]$.

## Depends on

- [Smooth cutoffs bracket the exterior resolvent tails](smooth-cutoffs-bracket-the-exterior-resolvent-tails.md)

## Proof depends on

- [Scaled cutoff commutator bounds the difference of smooth tail norms](scaled-cutoff-commutator-bounds-the-difference-of-smooth-tail-norms.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=301), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.3, p. 289, the two-step inequality for the converse in the proof of Lemma 12.7.
