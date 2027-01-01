# Compression identity for the relative-cone lift

**Lemma (Robert, Lemma 4.2, p. 5).** Let $A$ be a norm-separable, infinite-dimensional, simple, unital $C^*$-algebra with unique tracial state $\tau$ and strict comparison with respect to $\tau$. Let $\mathcal U$ be a free ultrafilter on $\mathbb N$, and write $A^{\mathcal U}$ for the norm ultrapower with its induced trace $\tau^{\mathcal U}$.

Let $(S_\tau,\tau_\Omega)$ be the reduced free product of $(A,\tau)$ with $(C([-2,2]),\sigma)$, where $\sigma$ is the variance-one semicircular state. Identify $A$ with its first free-product copy in $S_\tau$. Define the relative cone and its evaluation map by

$$
D(A,S_\tau)=\{f\in C([0,1],S_\tau):f(0)\in A\},\qquad \mathrm{ev}_1(f)=f(1).
$$

Let $\Theta:D(A,S_\tau)\to A^{\mathcal U}$ be a [relative-cone lift](relative-cone-lift-of-the-semicircular-free-product.md). With $p:A^{\mathcal U}\to M^{\mathcal U}$ and $\iota:S_\tau\to M^{\mathcal U}$ as defined there, this is a unital $*$-homomorphism that maps the constant copy of $A$ to the diagonal copy and satisfies $p\circ\Theta=\iota\circ\mathrm{ev}_1$ and $\tau^{\mathcal U}\circ\Theta=\tau_\Omega\circ\mathrm{ev}_1$. The trace identity alone would allow other maps: conjugation by a unitary of $A^{\mathcal U}$ keeps it, but can move the diagonal copy of $A$. Write $t$ for the scalar coordinate function $t(s)=s1_{S_\tau}$ on $[0,1]$. Define $B=\Theta(D(A,S_\tau))$ and $e=\Theta(1-t^2)$. There exists $r\in A^{\mathcal U}$ such that

$$
r^*br=\tau^{\mathcal U}(b)e\qquad\text{for every }b\in B.
$$

The same element $r$ works for all of $B$. In the proof of Lemma 4.2, strict comparison gives approximate compressions on finite subsets of $B$, and Kirchberg’s epsilon-test yields the exact identity.

## Depends on

- [Relative-cone lift of the semicircular free product](relative-cone-lift-of-the-semicircular-free-product.md)

## Sources

- Leonel Robert, [Strict comparison and selflessness](https://arxiv.org/pdf/2609.15776v2), arXiv:2609.15776v2, Sections 2.1–2.2, pp. 2–3, and Sections 3–4, pp. 4–5, for the notation and setup; Lemma 4.2 and its proof, p. 5.
