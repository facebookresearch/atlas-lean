# Inertia characters in a tower

Let $L \supseteq M \supseteq K$ be complete discretely valued fields whose residue fields are perfect of
characteristic $p > 0$, with $L/K$ and $M/K$ finite Galois, and let $G_0 \subseteq \operatorname{Gal}(L/K)$ and
$G'_0 \subseteq \operatorname{Gal}(M/K)$ be their inertia subgroups. For $s \in G_0$ let $\theta_0^{L/K}(s) \in k_L^\times$
be the residue of $s(\pi_L)/\pi_L$ for a uniformizer $\pi_L$ of $L$, the embedding $\theta_0$ of
[Embeddings of the quotients of the ramification filtration into the unit filtration](../ramification-groups-in-the-lower-numbering/embeddings-of-the-ramification-quotients.md)
applied to the class of $s$ and read in $k_L^\times$ through $U_L/U_L^1 \cong k_L^\times$, and define $\theta_0^{M/K}$ on
$G'_0$ likewise with a uniformizer of $M$. Then restriction to $M$ maps $G_0$ into $G'_0$, and for every $s \in G_0$

$$\theta_0^{M/K}(s|_M) = \theta_0^{L/K}(s)^{e(L/K)/e(M/K)}$$

in $k_L \supseteq k_M$, where $e(L/K)$ and $e(M/K)$ are the ramification indices of $L/K$ and $M/K$.

This is the case of the Stacks Project's Lemma 15.114.11 (Tag 0BU7), cited below, for complete discretely valued
fields, the source's $M/L/K$ being $L/M/K$ here: as $\mathcal{O}_L$ and $\mathcal{O}_M$ are local, the decomposition
groups are all of $\operatorname{Gal}(L/K)$ and $\operatorname{Gal}(M/K)$ and the inertia groups $I'$ and $I$, the kernels
of the actions on $k_L$ and on $k_M$, are $G_0$ and $G'_0$
([Residue Galois group as the quotient by inertia](../ramification-groups-in-the-lower-numbering/residue-galois-group-as-the-quotient-by-inertia.md),
[Ramification groups of a finite Galois extension of local fields](../ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md));
the characters $\theta'$ and $\theta$, $\sigma \mapsto$ the residue of $\sigma(\pi)/\pi$ for a uniformizer $\pi$, are
$\theta_0^{L/K}$ and $\theta_0^{M/K}$ read through $U_L/U_L^1 \cong k_L^\times$ and $U_M/U_M^1 \cong k_M^\times$
([Embeddings of the quotients of the ramification filtration into the unit filtration](../ramification-groups-in-the-lower-numbering/embeddings-of-the-ramification-quotients.md),
[Quotients of the unit filtration of a local field](../ramification-groups-in-the-lower-numbering/quotients-of-the-unit-filtration.md));
and $e'$ and $e$ are $e(L/K)$ and $e(M/K)$, as $\mathfrak{m}_K \mathcal{O}_L = \mathfrak{m}_L^{e(L/K)}$ and
$\mathfrak{m}_K \mathcal{O}_M = \mathfrak{m}_M^{e(M/K)}$
([The extended maximal ideal is a power of the maximal ideal](../ramification-index-and-inertia-degree/map-maximal-ideal-eq-pow-ramification-id.md)).

As in the Stacks Project, restriction maps $G_0$ into $G'_0$ as the two groups are the kernels of the actions on the
residue fields $k_L \supseteq k_M$. Choose uniformizers $\pi_L$ of $L$ and $\pi_M$ of $M$; then
$\pi_M = c\,\pi_L^{e(L/K)/e(M/K)}$ for some unit $c$ of $\mathcal{O}_L$. For $s \in G_0$ write $s(\pi_L) = u\,\pi_L$ for a
unit $u$ of $\mathcal{O}_L$ and $s(\pi_M) = b\,\pi_M$ for a unit $b$ of $\mathcal{O}_M$. Then

$$b\,\pi_M = s(\pi_M) = s(c)\,u^{e(L/K)/e(M/K)}\,\pi_L^{e(L/K)/e(M/K)} = \frac{s(c)}{c}\,u^{e(L/K)/e(M/K)}\,\pi_M,$$

and as $s \in G_0$, $b$ and $u^{e(L/K)/e(M/K)}$ have the same image in the residue field.

## Depends on

- [Ramification groups of a finite Galois extension of local fields](../ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md), for the inertia subgroups $G_0$ and $G'_0$
- [Embeddings of the quotients of the ramification filtration into the unit filtration](../ramification-groups-in-the-lower-numbering/embeddings-of-the-ramification-quotients.md), for $\theta_0^{L/K}$ and $\theta_0^{M/K}$
- [Quotients of the unit filtration of a local field](../ramification-groups-in-the-lower-numbering/quotients-of-the-unit-filtration.md), for $U_L/U_L^1 \cong k_L^\times$ and $U_M/U_M^1 \cong k_M^\times$

## Proof depends on

- [Residue Galois group as the quotient by inertia](../ramification-groups-in-the-lower-numbering/residue-galois-group-as-the-quotient-by-inertia.md), for $G_0$ and $G'_0$ the kernels of the actions of $\operatorname{Gal}(L/K)$ on $k_L$ and of $\operatorname{Gal}(M/K)$ on $k_M$, so that restriction maps $G_0$ into $G'_0$ and $s(c)/c$ has residue $1$
- [Embeddings of the quotients of the ramification filtration into the unit filtration](../ramification-groups-in-the-lower-numbering/embeddings-of-the-ramification-quotients.md), for $\theta_0$ independent of the uniformizer, so that $\theta_0^{L/K}$ and $\theta_0^{M/K}$ may be computed with $\pi_L$ and $\pi_M$
- [Additive valuations scale by the ramification index](../ramification-index-and-inertia-degree/add-val-algebra-map-eq-ramification-idx.md), applied to $\mathcal{O}_K \to \mathcal{O}_M$, $\mathcal{O}_K \to \mathcal{O}_L$ and $\mathcal{O}_M \to \mathcal{O}_L$, for $v_L(\pi_M) = e(L/K)/e(M/K)$
- [The extended maximal ideal is a power of the maximal ideal](../ramification-index-and-inertia-degree/map-maximal-ideal-eq-pow-ramification-id.md), for the source's ramification indices $e'$ and $e$ as $e(L/K)$ and $e(M/K)$

## Sources

- The Stacks Project, commit a04446e57ec1fbc252a871afcec7752fb2807b14,
  <https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/more-algebra.tex>,
  Section 15.114, "Galois extensions and ramification" (displays quoted inline; the source's $M/L/K$ is $L/M/K$ here):
  - Lemma 15.114.11 (Tag 0BU7), <https://stacks.math.columbia.edu/tag/0BU7>: "Let $A$ be a discrete valuation ring
    with fraction field $K$. Let $M/L/K$ be a tower with $M/K$ and $L/K$ finite Galois. Let $C$, $B$ be the integral
    closure of $A$ in $M$, $L$. Let $\mathfrak m' \subset C$ be a maximal ideal and set $\mathfrak m = \mathfrak m' \cap B$.
    Let $P \subset I \subset D \subset \text{Gal}(L/K) \quad\text{and}\quad P' \subset I' \subset D' \subset \text{Gal}(M/K)$
    be the wild inertia, inertia, decomposition group of $\mathfrak m$ and $\mathfrak m'$. Then the canonical surjection
    $\text{Gal}(M/K) \to \text{Gal}(L/K)$ induces surjections $P' \to P$, $I' \to I$, and $D' \to D$. Moreover these fit
    into commutative diagrams […] where $e'$ and $e$ are the ramification indices of $A \to C_{\mathfrak m'}$ and
    $A \to B_\mathfrak m$.", the second diagram being
    `I' \ar[r]_-{\theta'} \ar[d] & \mu_{e'}(\kappa(\mathfrak m')) \ar[d]^{(-)^{e'/e}} \\ I \ar[r]^-\theta & \mu_e(\kappa(\mathfrak m))`;
    and its proof: "The fact that under the map $\text{Gal}(M/K) \to \text{Gal}(L/K)$ the groups $P', I', D'$ map into
    $P, I, D$ is immediate from the definitions of these groups." and "To see the commutativity of the second diagram
    we choose a uniformizer $\pi'$ of $C_{\mathfrak m'}$ and a uniformizer $\pi$ of $B_\mathfrak m$. Then
    $\pi = c' (\pi')^{e'/e}$ for some unit $c'$ of $C_{\mathfrak m'}$. For $\sigma' \in I'$ the image $\sigma \in I$ is
    simply the restriction of $\sigma'$ to $L$. Write $\sigma'(\pi') = c \pi'$ for a unit $c \in C_{\mathfrak m'}$ and
    write $\sigma(\pi) = b \pi$ for a unit $b$ of $B_\mathfrak m$. Then $\sigma'(\pi) = b \pi$ and we obtain
    $b \pi = \sigma'(\pi) = \sigma'(c' (\pi')^{e'/e}) = \sigma'(c') c^{e'/e} (\pi')^{e'/e} = \frac{\sigma'(c')}{c'} c^{e'/e} \pi$
    As $\sigma' \in I'$ we see that $b$ and $c^{e'/e}$ have the same image in the residue field which proves what we
    want."
  - the character $\theta$, defined in the proof of Lemma 15.114.5 (Tag 09EE), <https://stacks.math.columbia.edu/tag/09EE>:
    "Set $C = B_\mathfrak m$. Then $I$ acts on $C$ over $A$ and trivially on the residue field of $C$. Let
    $\pi_A \in A$ and $\pi_C \in C$ be uniformizers. Write $\pi_A = u \pi_C^e$ for some unit $u$ in $C$. For
    $\sigma \in I$ write $\sigma(\pi_C) = \theta_\sigma \pi_C$ for some unit $\theta_\sigma$ in $C$." … "the image
    $\overline{\theta}_\sigma$ of $\theta_\sigma$ in $\kappa_C = \kappa(\mathfrak m)$ is an $e$th root of unity. We
    obtain a map $\theta : I \longrightarrow \mu_e(\kappa(\mathfrak m)),\quad \sigma \mapsto \overline{\theta}_\sigma$"
    … "We claim that $\theta$ is a homomorphism of groups and independent of the choice of uniformizer $\pi_C$.";
  - Definition 15.114.3 (Tag 09EC), <https://stacks.math.columbia.edu/tag/09EC>: "The decomposition group of
    $\mathfrak m$ is the subgroup $D = \{\sigma \in G \mid \sigma(\mathfrak m) = \mathfrak m\}$." and "The inertia group of
    $\mathfrak m$ is the kernel $I$ of the map $D \to \text{Aut}(\kappa(\mathfrak m)/\kappa_A)$."
