# Hadamard conjugation for group-based models

Let $n \ge 1$ and let $T$ be the reduced leaf-labelled tree of the [edge-length spectrum](k3st-edge-length-spectrum.md): a finite tree without vertices of degree two whose leaves are labelled $0, 1, \dots, n$. Each edge $e$ carries Kimura three-substitution-type (K3ST) parameters $q_e(\alpha), q_e(\beta), q_e(\gamma) \ge 0$, the substitution types $\epsilon, \alpha, \beta, \gamma$ forming the Klein group $\mathbb{Z}_2 \times \mathbb{Z}_2$ acting on the four nucleotides. The character state changes along $e$ by a random substitution (the edge increment), and the increments of distinct edges are independent; the increment of $e$ has the law given by the exponential transition matrix

$$
\exp\Bigl(\sum_{\theta \in \{\alpha, \beta, \gamma\}} q_e(\theta)\,(t_\theta - I)\Bigr),
$$

where $t_\theta$ is the permutation matrix of the substitution of type $\theta$ and $I$ is the identity matrix. Index rows and columns of $2^n \times 2^n$ matrices by subsets of $[n] = \{1, \dots, n\}$, the first index giving the row and the second the column.

A site with character states $\chi(0), \chi(1), \dots, \chi(n)$ at the leaves determines the sets $S_\theta = \{i \in [n] : t_\theta(\chi(0)) = \chi(i)\}$ for $\theta \in \{\epsilon, \alpha, \beta, \gamma\}$, where $t_\theta$ is the substitution of type $\theta$; its site pattern is coded by the pair $(A, B) = (S_\alpha \cup S_\gamma, S_\beta \cup S_\gamma)$, from which $S_\gamma = A \cap B$, $S_\alpha = A \setminus B$, $S_\beta = B \setminus A$ and $S_\epsilon = [n] \setminus (A \cup B)$ are recovered. The sequence probability spectrum $P_T$ has entry $p_{A,B}$ in row $A$ and column $B$, the probability of the site pattern coded by $(A, B)$. The edge-length spectrum $Q_T$ is placed to agree with this coding: a single substitution of type $\alpha$, $\beta$ or $\gamma$ on the edge $e_C$ whose split separates $C \subseteq [n]$ from leaf $0$ produces the pattern $(C, \emptyset)$, $(\emptyset, C)$ or $(C, C)$ respectively, so $Q_{C, \emptyset} = q_{e_C}(\alpha)$, $Q_{\emptyset, C} = q_{e_C}(\beta)$, $Q_{C, C} = q_{e_C}(\gamma)$, the entry $Q_{\emptyset,\emptyset} = -K$ with $K$ the sum of all edge parameters, and all other entries are zero. (This is the placement of the source's defining display of $q_{A,B}$ and of the sentence after it; the example matrix of its Figure 1 and that figure's caption place $q(\alpha)$ and $q(\beta)$ in transposed positions. The placement here is the one under which the entrywise computation in the proof of Theorem 7 and the one-edge identities of Section 2 hold.) Let $H_n$ be the Sylvester Hadamard matrix of order $2^n$, so $H_n^{-1} = 2^{-n}H_n$. Hendy and Snir (2008, Theorem 7, equations (8) and (9)) prove that $P_T$ is determined by $Q_T$ through an entrywise exponential after Hadamard conjugation, and that $Q_T$ is recovered from $P_T$ by the entrywise logarithm when its arguments are positive; written in the form used in their proof and in their equation (9),

$$H_nP_TH_n = \mathrm{Exp}(H_nQ_TH_n), \qquad Q_T = H_n^{-1}\,\mathrm{Ln}(H_nP_TH_n)\,H_n^{-1}.$$

Hence all edge parameters, and the support of $Q_T$, are recovered from the expected pattern frequencies. The nonempty split entries of the support, that is, those away from $(\emptyset, \emptyset)$, where $-K$ is stored, record exactly the edges with positive total weight $q_e(\alpha) + q_e(\beta) + q_e(\gamma)$: contracting an internal edge whose three parameters vanish changes neither $Q_T$ nor $P_T$. So the expected pattern frequencies determine the tree obtained from $T$ by contracting its zero-weight edges, and they determine $T$ itself when every internal edge of $T$ has positive total weight. This is the invertible relationship between a tree with K3ST edge parameters and the expected nucleotide pattern frequencies reported by Hendy, Penny and Steel (1994), extending the transform for the two-state Cavender–Farris model.

## Expansion

1. Specify the one-edge K3ST transition and rate matrices, their simultaneous diagonalization by the $4\times4$ Hadamard matrix (Observation 2), and the one-edge exponential and logarithm identities of equations (2)–(3) with consistent normalization and placement.
2. State the reversible site-pattern coding by pairs of subsets and define the sequence probability spectrum. Establish that the coding agrees with the row and column placement of the edge-length spectrum, that zero-weight splits are invisible in its support, and that contracting a zero-weight internal edge preserves both spectra.
3. State the even/odd endpoint and edge-disjoint path description of pathsets, the cancellation and parity identities for substitutions on them, and the interpretation of the entries of $H_nP_TH_n$ as signed joint probabilities of net substitutions on two pathsets.
4. Combine the pathset identities to prove $H_nP_TH_n=\operatorname{Exp}(H_nQ_TH_n)$ as in Theorem 7, equation (14), and derive the entrywise logarithmic inverse of equation (9) under its positivity condition.
5. State the two-state Cavender–Farris transform and the earlier $4^n$-component vector formulation, including its correspondence with the matrix formulation.

## Depends on

- [The Klein group of K3ST substitutions](k3st-substitution-group.md)
- [The sparse K3ST edge-length spectrum](k3st-edge-length-spectrum.md)

## Proof depends on

- [The pathset of a subset of leaves](leaf-parity-pathset.md)
- [Pathset distances in the transformed edge-length spectrum](pathset-distances-of-edge-spectrum.md)

## Sources

- M. D. Hendy and S. Snir, Hadamard conjugation for the Kimura 3ST model: combinatorial proof using path sets, IEEE/ACM Trans. Comput. Biol. Bioinform. 5 (2008), 461–471; Sections 2–5, Figure 1, Theorem 7 and equations (8)–(9) in the numbering of the arXiv version, arXiv:q-bio/0505055v2. <https://doi.org/10.1109/TCBB.2007.70227>
- M. D. Hendy, D. Penny and M. A. Steel, A discrete Fourier analysis for evolutionary trees, Proc. Natl. Acad. Sci. USA 91 (1994), 3339–3343, abstract. <https://doi.org/10.1073/pnas.91.8.3339>
