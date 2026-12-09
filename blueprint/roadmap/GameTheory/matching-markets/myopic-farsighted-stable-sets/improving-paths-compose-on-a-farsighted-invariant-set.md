# Improving paths compose on a farsighted-invariant set

In a marriage market with farsighted and myopic agents, call a set $\Phi$ of matchings *farsighted-invariant* if every farsighted agent has the same mate in all matchings of $\Phi$. With $\to$ the [myopic-farsighted improving path](myopic-farsighted-improving-paths-and-stable-sets.md) relation: if $\mu \to \mu'$, $\mu' \to \mu''$, $\mu \ne \mu''$, and every farsighted agent has the same mate in $\mu'$ and $\mu''$, then $\mu \to \mu''$. In particular $\to$ is transitive on any farsighted-invariant set, for pairwise distinct matchings.

## Depends on

- [Myopic-farsighted improving paths and stable sets](myopic-farsighted-improving-paths-and-stable-sets.md)

## Proof depends on

None beyond the statement prerequisites.

Concatenate a path from $\mu$ to $\mu'$ with a path from $\mu'$ to $\mu''$, sharing $\mu'$. Each step of the second path is valid for a path ending at $\mu''$. A step of the first path that relies on a myopic agent compares consecutive matchings, so it is unchanged. A step that relies on a farsighted agent $i$ needs $\mu'(i) \mathrel{P_i} \mu_l(i)$. As $\mu'(i) = \mu''(i)$, this is the condition $\mu''(i) \mathrel{P_i} \mu_l(i)$ that the longer path requires. So the concatenation is an improving path from $\mu$ to $\mu''$.

## Sources

- Battal Doğan and Lars Ehlers, "Existence of myopic-farsighted stable sets in matching markets", Econometrica (2026), Section 3.1, Lemma 1 (stated there for $\mu, \mu', \mu''$ in a farsighted-invariant set) and its proof in Appendix A, which uses only that every farsighted agent has the same mate in $\mu'$ and $\mu''$; read in the authors' accepted manuscript. <https://doi.org/10.3982/ECTA24060>
