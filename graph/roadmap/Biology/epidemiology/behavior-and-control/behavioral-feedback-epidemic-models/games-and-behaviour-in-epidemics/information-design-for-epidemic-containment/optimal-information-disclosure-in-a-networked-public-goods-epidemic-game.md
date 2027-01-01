# Optimal information disclosure in a networked public-goods epidemic game

**Setting.** Individuals are the vertices of a graph $G = (V,E)$, $|V| = n$, with neighbourhoods $N_k$. Individual $k$ chooses a preventive effort $x_k \ge 0$ at marginal cost $c > 0$ and is safe with probability $b(\mathcal{E}_k(x);\iota)$, where $\mathcal{E}_k(x) = x_k + \sum_{j \in N_k} x_j$ is the effort in its closed neighbourhood and $\iota \in \{h,l\}$ is the unknown infection level; $b(\cdot;\iota)$ is increasing and strictly concave with $b(\cdot;h) < b(\cdot;l)$. A government commits to a signalling policy $\pi(\iota_S \mid \iota)$; individuals update a prior $\mu_0$ by Bayes' rule to a posterior belief $\mu = \mu_\pi(h \mid \iota_S)$ and play a Nash equilibrium of the public-goods game with expected utility $\mu\,b(\mathcal{E}_k;h) + (1-\mu)\,b(\mathcal{E}_k;l) - c\,x_k$. The **unilateral effort** $e^\ast(\mu)$ solves

$$\mu\, b'(e^\ast;h) + (1-\mu)\, b'(e^\ast;l) = c,$$

and is assumed strictly increasing in $\mu$. Assume also $c < b'(0;l)$ (the source's Assumption 2: even when certain that the infection level is low, individuals take some positive unilateral effort); the source's Example 2 shows that the theorems below can fail without it. The government picks $\pi$ in an optimistic (best equilibrium) or pessimistic (worst equilibrium) Stackelberg sense.

**Theorem (structure of equilibrium objectives).** Let $\alpha(G)$ be the independence number of $G$.
1. The largest expected aggregate effort over Nash equilibria equals $\alpha(G)\,\mathbb{E}[e^\ast]$, attained by the specialised equilibrium in which a maximum independent set exerts $e^\ast$ and everyone else free-rides.
2. The smallest equals $m(G)\,\mathbb{E}[e^\ast]$ for a graph constant $m(G)$, attained by distributed equilibria when they exist.
3. For the objective "probability that a random individual is safe", if a distributed equilibrium (one in which every individual exerts positive effort) exists, the worst equilibrium value is $\mathbb{E}[b(e^\ast_{\iota_S};\iota)]$, attained by the distributed equilibria.

**Theorem (when to disclose).** With absolute risk aversion $\mathcal{A}(Q) = -Q''/Q'$ and prudence $\mathcal{P}(Q) = -Q'''/Q''$, let $\Delta b = b(\cdot;h) - b(\cdot;l)$ and

$$\mathcal{R}(b;\mu) = \mathcal{A}(\Delta b) - \tfrac{1}{2}\mathcal{P}(b), \qquad \tilde{\mathcal{R}}(b;\mu) = \mathcal{A}(\Delta b) - \tfrac{1}{2}\big(\mathcal{P}(b) + \mathcal{A}(b)\big).$$

Here $b = \mu\,b(\cdot;h) + (1-\mu)\,b(\cdot;l)$ and $\Delta b$ are the functions of effort entering these formulas, and all of them are evaluated at $e^\ast(\mu)$. For the aggregate-effort objective (optimistic or pessimistic government), if $\mathcal{R} > 0$ for all induced beliefs then **no disclosure** is optimal, and if $\mathcal{R} < 0$ for all beliefs then **full disclosure** is optimal; the same holds for the pessimistic safety objective, when a distributed equilibrium exists, with $\tilde{\mathcal{R}}$ in place of $\mathcal{R}$. If the sign of $\mathcal{R}$ changes once from negative to positive (positive to negative) as $\mu$ increases, exaggerating (downplaying) the infection level is optimal.

## Remarks

In arXiv:2207.11578v1, Pathak and Kulkarni state part 3 without that condition: the worst equilibrium value of the safety objective equals $\mathbb{E}_{\iota,\iota_S}[b(e^\ast_{\iota_S};\iota)]$, and distributed equilibria, when there are any, reach that value of the objective (Theorem 1, part 3); their Theorem 2, part 3, on the pessimistic safety objective, rests on it. Their proof of part 3 cites their Lemma 2, by which every equilibrium has aggregate benefit at least $n\,b(e^\ast)$, with equality at a distributed equilibrium as soon as one exists (Appendix A.1 and A.2).

## Sources

- Shraddha Pathak, Ankur A. Kulkarni, "A scalable Bayesian persuasion framework for epidemic containment on heterogeneous networks", Journal of Mathematical Economics 119 (2025), 103134, <https://doi.org/10.1016/j.jmateco.2025.103134>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2207.11578v1.
- Shraddha Pathak, Ankur A. Kulkarni, "A Scalable Bayesian Persuasion Framework for Epidemic Containment on Heterogeneous Networks", arXiv:2207.11578v1 (2022), Section 3 (Definitions 1–3, Equation for $e^\ast$), Theorem 1, Lemma 1, Theorem 2, Theorem 3, Appendix A.1 (Lemma 2), Appendix A.2 (the proof of Theorem 1) and Appendix A.3 (the proof of Theorem 2), <https://doi.org/10.48550/arXiv.2207.11578>.
