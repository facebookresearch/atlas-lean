# The $j$-function is invariant under the modular group

For $\tau$ in the upper
half-plane and $\gamma \in \mathrm{SL}_2(\mathbb{Z})$, the lattices $[1, \gamma\tau]$ and
$[1, \tau]$ have the same $j$-invariant: $j(\gamma\tau) = j(\tau)$ for the $j$-function
$j(\tau) = j([1, \tau])$.

## Sources

- Sutherland, *18.783 Elliptic Curves*, Lecture 15, Definition 15.7 and Lemma 15.9, p. 6: "For any τ, τ′ ∈ H we have j(τ) = j(τ′) if and only if τ′ = γτ for some γ ∈ Γ" (this is the implication from $\tau' = \gamma\tau$ to $j(\tau') = j(\tau)$); here it follows from `PeriodPair.isHomothetic_ofTau_iff` and `PeriodPair.jInvariant_eq_of_isHomothetic`.
