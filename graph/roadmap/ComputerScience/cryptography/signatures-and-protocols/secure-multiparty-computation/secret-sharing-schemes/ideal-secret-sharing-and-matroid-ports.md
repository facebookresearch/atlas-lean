# Ideal secret-sharing schemes are matroid ports

Brickell and Davenport proved that the access structure of every ideal secret-sharing scheme is determined by a matroid: it is a matroid port, and for connected structures the matroid is unique.

**Theorem (Brickell–Davenport, 1991).** Let $P$ be a finite set of parties and $\Gamma$ an access structure on $P$, a monotone family of subsets with $\emptyset \notin \Gamma$, which is connected, meaning every party lies in some minimal set of $\Gamma$. Let $\Sigma$ be a perfect secret-sharing scheme for $\Gamma$ with finite secret domain $S$ of size $\lvert S \rvert \ge 2$: for every probability distribution on secrets with full support, the shares of a set in $\Gamma$ determine the secret and the shares of a set outside $\Gamma$ are independent of it. Call $\Sigma$ ideal if every party's share domain has the same size as $S$. If $\Sigma$ is ideal, then there is a unique connected matroid $\mathcal{M}$ on the ground set $P \cup \{p_0\}$, where $p_0$ is a new element representing the dealer, such that the minimal sets of $\Gamma$ are exactly the sets $C \setminus \{p_0\}$ for the circuits $C$ of $\mathcal{M}$ that contain $p_0$; that is, $\Gamma$ is the port of $\mathcal{M}$ at $p_0$. The converse fails: there are matroid ports, such as ports of the Vámos matroid, that admit no ideal scheme.

## Expansion

Take the secret uniformly distributed on $S$, which is allowed since perfectness holds for every full-support distribution, and define $r(A) = H(\text{shares of } A)/\log \lvert S \rvert$ for $A \subseteq P \cup \{p_0\}$, where the share of $p_0$ is the secret. Shannon entropy is monotone and submodular, so $r$ is a polymatroid rank function, and ideality together with perfectness forces $r$ to be integer-valued with $r(\{p\}) \le 1$ for every element, which makes it a matroid rank function. Perfectness translates into $r(A \cup \{p_0\}) = r(A)$ for $A \in \Gamma$ and $r(A \cup \{p_0\}) = r(A) + 1$ for $A \notin \Gamma$, from which the circuits through $p_0$ are read off; uniqueness for connected structures follows from the fact that a connected matroid is determined by its circuits through one element. The hypothesis $\lvert S \rvert \ge 2$ is needed for the normalization by $\log \lvert S \rvert$ and for the distinction between qualified and unqualified sets to be meaningful.

Key unstated prerequisites needed before this node is ready for formalization:

- Perfect and ideal secret sharing with a nontrivial finite secret domain, and the uniform secret distribution.
- Shannon entropy inequalities and the polymatroid defined by a secret-sharing scheme.
- Matroids, circuits, connectivity and matroid ports, including the uniqueness of a connected matroid from its circuits through one element.

## Depends on

- [Secret sharing for every monotone access structure](generic-construction-for-access-structures.md)

## Proof depends on

- [Secret sharing for every monotone access structure](generic-construction-for-access-structures.md)
- [Monotone span programs and linear secret sharing](monotone-span-programs.md)

## Sources

- E. F. Brickell and D. M. Davenport, "On the classification of ideal secret sharing schemes", J. Cryptology 4(2) (1991), 123–134, [https://doi.org/10.1007/bf00196772](https://doi.org/10.1007/bf00196772) (the main theorem on the classification of ideal secret-sharing schemes and the matroid construction).
