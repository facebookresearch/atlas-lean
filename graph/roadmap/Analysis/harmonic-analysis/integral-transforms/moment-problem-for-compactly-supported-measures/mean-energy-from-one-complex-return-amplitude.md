# Mean energy from one complex return amplitude

At a known time $t>0$, measure the **complex** number $c=\langle v,e^{-itA}v\rangle$ for a unit vector $v$ and a self-adjoint generator $A$. Inner products are linear in the second variable. Suppose the spectral law in this state is supported in a known band $[a,b]$, $a<b$; the endpoints need not themselves be observed energies. What are the possible values of $\langle v,Av\rangle$? No dimension or level multiplicities are prescribed. In particular this is not a measurement of $|c|^2$ or of the full operator $e^{-itA}$.

Use the phase coordinate $X=t(\lambda-a)\in[0,T]$, $T=t(b-a)$, and rotate and conjugate the record to $z=e^{-ita}\overline c$. A compatible law has $\mathbb E e^{iX}=z$; its mean energy is $a+\mathbb E X/t$. First require $|z|\le1$. If $T<2\pi$, require also $\operatorname{Re}(e^{-iT/2}z)\ge\cos(T/2)$. These are the entire feasibility conditions.

**Strictly inside the unit circle.** For $|z|<1$, draw the ray from $1$ through $z$ to its second intersection $e^{i\beta}$ with the unit circle. Define

$$w(z)=\frac{|1-z|^2}{2(1-\operatorname{Re}z)},\qquad e^{i\beta}=1+(z-1)/w(z),\quad 0<\beta<2\pi,\qquad L(z)=w(z)\beta.$$

Thus $z=(1-w)+we^{i\beta}$ with $0<w<1$. Put $z'=e^{iT}\bar z$. The exact interval of phase means is

$$L(z)\ \le\ \mathbb E X\ \le\ T-L(z').$$

The unique minimizing law has weights $1-w(z),w(z)$ at $0,\beta$. The unique maximizing law is obtained by applying $y\mapsto T-y$ to the minimizing law for $z'$. Every intervening mean occurs. This construction works even when the band spans many full turns. For fixed feasible $T,z$ with $|z|<1$, the quadratic Wasserstein distance to the minimizing law is at most a finite constant depending only on $T,z$ times $\sqrt{\mathbb E X-L(z)}$; the reflected bound holds at the upper endpoint. The exponent cannot be improved in general, even with the band and complex record fixed.

**On the unit circle.** If $|z|=1$, take precisely the lifts $x\in[0,T]$ with $e^{ix}=z$. All compatible laws are the probabilities supported on these points; all means between the first and last lift occur, with point masses as the unique endpoint laws. In particular $z=1$ does not by itself force zero mean if $T\ge2\pi$. For a band reduced to one energy $a=b$, the sole possible record is $c=e^{-ita}$ and the mean is $a$.

## Depends on

- [Scalar spectral measure of a vector](../../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): the measure used here is the scalar spectral probability of the labeled state, not the spectrum counted with multiplicity. More generally it is obtained by evaluating the spectral projections at $v$ if $A$ is unbounded elsewhere. Bounded support of this probability ensures that $v$ belongs to the operator domain, and its mean is $\langle v,Av\rangle$.
- [Characteristic function of a measure](../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md): the convention for a characteristic function is $\mathbb E e^{isX}$. The record in the phase coordinate is exactly one such value, at $s=1$. The distribution to be recovered or bounded is on the real interval $[0,T]$, not on phases modulo $2\pi$.

## Proof depends on

- [The unitary exponential of a self-adjoint operator](../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): spectral calculus expresses $c$ as the average of $e^{-it\lambda}$, so the affine change of energies gives the asserted phasor mean. Conversely every phase law on $[0,T]$ is realized by multiplication by $a+X/t$ on its $L^2$ space with the constant unit state. Thus the feasible phasors form exactly the convex hull of the arc $e^{ix}$, $0\le x\le T$: expectations belong to the closed convex hull and any finite convex combination is attained. The convex hull of a short or long arc with $0<T<2\pi$ is the disc cut by its endpoint chord on the side containing the arc (its two boundary pieces are the arc and the chord). This is precisely the displayed half-plane test. At $T\ge2\pi$ the full circle is available. For a unit phasor mean, $\mathbb E|e^{iX}-z|^2=1-|z|^2=0$, proving the lift description, including the single-lift case.

For a feasible $|z|<1$, the second intersection used in the construction satisfies $\beta\le T$. This is automatic for $T\ge2\pi$; otherwise the ray from the chord endpoint $1$ through a point in the permitted half-plane stays in that half-plane beyond $z$, so its far endpoint is on the permitted arc. Solving $|1+(z-1)/w|=1$ gives the specified $w$. It remains to prove that no other way of averaging phases, including using later lifts, can lower the mean.

For $0<\beta<2\pi$ define

$$B=\frac{\beta\cos\beta-\sin\beta}{1-\cos\beta},\qquad C=\frac{\cos\beta-1+\beta\sin\beta}{1-\cos\beta},\qquad G(x)=x-B(\cos x-1)-C\sin x.$$

This function has $G(0)=G(\beta)=G'(\beta)=0$ by substitution. Rolle's theorem supplies a further zero of $G'$ strictly between zero and $\beta$. The derivative $1+B\sin x-C\cos x$ admits at most two zeros in one period, counted with multiplicity: a shifted sinusoid can cross a horizontal level twice, or touch it once with multiplicity two. The two zeros just found are therefore simple and are the only ones modulo $2\pi$. Since $G(2\pi)=2\pi>G(\beta)$, $G'$ is positive after $\beta$ up to $2\pi$, negative between its two zeros and positive before the first. Hence $G\ge0$ on the first turn, with just the two specified zeros, a positive right slope at zero and a strict quadratic minimum at $\beta$. Since $G(x+2\pi)=G(x)+2\pi$, there are no other contacts anywhere on $x\ge0$.

The expectation of the trigonometric part of $G$ depends only on $z$. Computing it in the chord law therefore gives the exact deficit identity

$$\mathbb E G(X)=\mathbb E X-w\beta.$$

It is nonnegative, and equality requires support on $0,\beta$, with the masses then fixed by $z$. Applying the same proof to $Y=T-X$ gives the upper endpoint and its equality case, since $\mathbb E e^{iY}=e^{iT}\bar z$. Mixing the two laws preserves the phasor and attains each intermediate real mean. If $z$ is on the straight edge of the short-arc hull, the two endpoint laws can coincide; nothing in the proof requires an interval of positive width.
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): work first in phase coordinates. Let $S=\{0,\beta\}$ and let $J(x)$ be one if a nearest contact is zero and zero if it is $\beta$, deciding the midpoint tie in either fixed way. Define $H(x)=(1-\cos(x-\beta))/(1-\cos\beta)$. We have $H(0)=1$, $H(\beta)=H'(\beta)=0$. On the whole compact interval $[0,T]$ there are finite constants $K_1,K_2$ (depending on the band length and oriented chord) such that

$$\operatorname{dist}(x,S)^2\le K_1G(x),\qquad |J(x)-H(x)|\le K_2G(x).$$

Near zero the numerators are respectively $O(x^2)$ and $O(x)$ while $G$ has positive slope. Near $\beta$ both are $O((x-\beta)^2)$, controlled by the quadratic minimum. Away from these neighborhoods $G$ has a positive minimum and both numerators are bounded, even across the midpoint tie. Thus the suprema of the two ratios off the contacts give permissible constants. In particular this handles $\beta=T$ as a one-sided endpoint.

Let $\epsilon=\mathbb E X-L(z)$. Project to a nearest contact: the coupling moves mass at squared cost at most $K_1\epsilon$. Its mass at zero is $\mathbb E J$. We also have $\mathbb E H=1-w$, by evaluating this affine functional of the phasor in the minimizing law. The second inequality therefore bounds the projected mass error by $K_2\epsilon$, rather than only its square root. Correcting that mass on $S$ costs at most $\beta^2 K_2\epsilon$ in squared distance. Composing the couplings and using the $L^2$ triangle inequality bounds $W_2$ by $(\sqrt{K_1}+\beta\sqrt{K_2})\sqrt\epsilon$. Reflection gives the identical conclusion for the upper law with its own chord constants. Physical energy distances are phase distances divided by $t$, and the phase excess is $t$ times the energy excess.

For sharpness fix $T=2\pi$, $z=0$, so the lower law has equal mass at $0,\pi$. For small $s>0$ put $p=\cos s/(1+\cos s)$ at zero and $(1-p)/2$ at each of $\pi-s,\pi+s$. The phasor is still exactly zero. Its mean excess is $\pi/(1+\cos s)-\pi/2=\pi s^2/8+O(s^4)$. In any coupling to the lower law, the displaced mass must travel at least $s$, giving $W_2^2\ge(1-p)s^2$. An exponent greater than $1/2$ in a bound by a power of the excess fails as $s\downarrow0$ for this single fixed record.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5), printed p. 64, for state expectation; §3.1, (3.17)–(3.18), printed p. 102, for scalar spectral integrals and their norms; §5.1, Theorem 5.1(i), printed p. 145, for the unitary evolution convention. The single-record range and chord formulas, extremizers, deficit, transportation estimate and sharpness example are deductions here.
