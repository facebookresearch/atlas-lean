# Fourfold-Commutator Termination of the CC Similarity Transform

For a Hamiltonian with at most two-body interactions and any cluster operator, the Baker-Campbell-Hausdorff expansion of the similarity-transformed Hamiltonian terminates exactly after the fourfold nested commutator.

Let the one-particle space have finite dimension $M$ with orthonormal spin orbitals, reference determinant $\Phi_0$ occupying orbitals $1,\dots,N$ with $1 \le N < M$, occupied indices $i,j$ and virtual indices $a,b$. Let

$$
H = h_0 + \sum_{pq} h_{pq} \, a_p^\dagger a_q + \frac{1}{4} \sum_{pqrs} \langle pq \| rs \rangle \, a_p^\dagger a_q^\dagger a_s a_r
$$

with arbitrary complex coefficients, and let $T$ be any cluster operator, that is any complex linear combination of excitation operators $a_{a_1}^\dagger \cdots a_{a_k}^\dagger a_{i_k} \cdots a_{i_1}$ with $1 \le k \le N$. Write $[X, Y] = XY - YX$.

**Theorem.** The following identity holds exactly:

$$
e^{-T} H e^{T} = H + [H, T] + \frac{1}{2!} [[H, T], T] + \frac{1}{3!} [[[H, T], T], T] + \frac{1}{4!} [[[[H, T], T], T], T] .
$$

Every nested commutator of order at least five vanishes, and for the one-body part of $H$ every nested commutator of order at least three vanishes. Consequently, for any truncation of the excitation space, the coupled-cluster energy and amplitude equations $\langle \Phi_0 | e^{-T} H e^{T} | \Phi_0 \rangle = E$ and $\langle \Phi_\mu | e^{-T} H e^{T} | \Phi_0 \rangle = 0$ are polynomial equations of total degree at most four in the cluster amplitudes.

## Context

Termination is what makes coupled-cluster theory computationally practical: although $e^{T}$ is an infinite-looking series, the transformed Hamiltonian is an explicit quartic polynomial in the amplitudes. It also underlies the connected structure of the CC equations and their size extensivity.

## Depends on

None.

## Proof depends on

None.

## Expansion

The identity $e^{-T} H e^{T} = \sum_{k \ge 0} \frac{1}{k!} \mathrm{ad}_T^k(H)$ with $\mathrm{ad}_T(X) = [X, T]$ follows from differentiating $s \mapsto e^{-sT} H e^{sT}$. The operators $a_i$ (occupied) and $a_a^\dagger$ (virtual) anticommute pairwise and generate a Grassmann algebra in which $T$ is an even element, hence central. For an elementary operator $b \in \{a_p, a_p^\dagger\}$, either $b$ lies in that algebra and $[b, T] = 0$, or $b$ anticommutes with each generator up to a scalar and $[b, T]$ is an element of the algebra; in both cases $[[b, T], T] = 0$. Since $\mathrm{ad}_T$ is a derivation, $\mathrm{ad}_T^{m+1}$ annihilates every product of $m$ elementary operators, and two-body terms are products of four. A fully rigorous proof needs the canonical anticommutation relations, the derivation property of commutators, the exponential conjugation series for a nilpotent-generated operator, and the degree count in the amplitudes.

## Sources

- [I. Shavitt and R. J. Bartlett, Many-Body Methods in Chemistry and Physics, Cambridge Univ. Press (2009), Ch. 9](https://doi.org/10.1017/CBO9780511596834)
