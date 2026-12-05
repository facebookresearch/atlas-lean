# Koenigsmann's Lemma 17(b), with the Jacobson radical

Let $\Delta$ be a nonempty set of
primes and $R$ the subring `Rat.integralAtPrimesSubring Δ`
$= \bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$ of $\mathbb{Q}$. Then

$$\tilde R = \{x \in \mathbb{Q} \mid \neg \exists y \in J(R),\ x y = 1\} =
  \bigcup_{\ell \in \Delta} \mathbb{Z}_{(\ell)},$$

where $J(R)$ is the image in $\mathbb{Q}$ of the Jacobson radical `Ideal.jacobson ⊥` of $R$.

The source assumes $\Delta$ finite; the proof does not use it.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2, p. 15, Step 4: "Define $\tilde R := \{x \in \mathbb{Q} \mid \neg\exists y \in J(R) \text{ with } x \cdot y = 1\}$", and Lemma 17(b): "$\tilde R = \bigcup_{l \in \Delta} \mathbb{Z}_{(l)}$, provided $\Delta \ne \emptyset$, i.e., provided $R \ne \mathbb{Q}$."
