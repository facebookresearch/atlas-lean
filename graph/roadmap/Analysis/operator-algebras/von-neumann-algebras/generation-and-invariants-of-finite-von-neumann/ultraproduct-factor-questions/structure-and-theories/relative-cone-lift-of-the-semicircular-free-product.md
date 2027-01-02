# Relative-cone lift of the semicircular free product

**Lemma (Robert, Lemma 3.2, p. 4).** Let $A$ be a norm-separable, infinite-dimensional, simple, unital $C^*$-algebra with unique tracial state $\tau$ and strict comparison with respect to $\tau$. Fix a free ultrafilter $\mathcal U$ on $\mathbb N$. Write $A^{\mathcal U}$ for the norm ultrapower with trace $\tau^{\mathcal U}$ and $M^{\mathcal U}$ for the tracial ultrapower of $M=\pi_\tau(A)''$, where $\pi_\tau$ is the GNS representation of $\tau$. Let $p:A^{\mathcal U}\to M^{\mathcal U}$ be the canonical quotient.

Let $(S_\tau,\tau_\Omega)$ be the reduced free product of $(A,\tau)$ with $(C([-2,2]),\sigma)$, where $\sigma$ is the variance-one semicircular state. Let $\iota:S_\tau\to M^{\mathcal U}$ be any unital trace-preserving embedding whose restriction to the first free-product copy of $A$ is $A\xrightarrow{\pi_\tau}M\hookrightarrow M^{\mathcal U}$, where the second arrow is the diagonal inclusion. Set

$$
D(A,S_\tau)=\{f\in C([0,1],S_\tau):f(0)\in A\},\qquad \mathrm{ev}_1(f)=f(1),
$$

using the first free-product copy of $A$ in the condition on $f(0)$. There is a unital $*$-homomorphism $\Theta:D(A,S_\tau)\to A^{\mathcal U}$ that maps the constant copy of $A$ to the diagonal copy and satisfies

$$
p\circ\Theta=\iota\circ\mathrm{ev}_1,\qquad \tau^{\mathcal U}\circ\Theta=\tau_\Omega\circ\mathrm{ev}_1.
$$

The lift is on the relative cone $D(A,S_\tau)$; the lemma does not assert a lift on $S_\tau$ itself.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)

## Sources

- Leonel Robert, [Strict comparison and selflessness](https://arxiv.org/pdf/2609.15776v2), arXiv:2609.15776v2, Sections 2.1–2.2, pp. 2–3; Section 3, Lemmas 3.1–3.2 and diagram (1), p. 4.
