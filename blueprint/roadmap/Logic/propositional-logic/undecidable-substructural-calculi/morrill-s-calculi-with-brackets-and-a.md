# Morrill's calculi with brackets and a subexponential

Morrill's calculi with brackets and a subexponential are two cut-free sequent calculi, the 2015 calculus ${!}^{2015}_{\mathbf b}\mathbf{MALC}^{*}\mathbf{b}(\mathrm{st})$ and the 2018 calculus ${!}^{2018}_{\mathbf b}\mathbf{MALC}^{*}\mathbf{b}(\mathrm{st})$, which share every rule except right promotion and contraction.

**Formulas** are built from atoms and the unit $\mathbf{1}$ with the product $A \cdot B$, the divisions $C / B$ and $A \backslash C$, the additives $A \vee B$ and $A \wedge B$, the bracket modalities $\langle\rangle A$ and $[]^{-1}A$, and the subexponential ${!}A$.

**Zones and sequents.** A *stoup* $\zeta$ is a finite multiset of formulas, a *tree term* is a formula or a bracketed zone $[\zeta; \Gamma]$, and a *zone* (the source's meta-formula) $\zeta; \Gamma$ is a stoup $\zeta$ with a finite, possibly empty, sequence $\Gamma$ of tree terms; an empty stoup is omitted. A one-hole context $K$ is either the hole or a frame $\zeta; \Delta_1, [-], \Delta_2$ placed in the hole of a context, and $K(\zeta; \Gamma)$ is the zone obtained by filling the hole with $\zeta; \Gamma$, which then sits at any bracket depth. A sequent is $z \Rightarrow A$ with $z$ a zone and $A$ a formula.

**Rules common to both calculi.** Stoups of the premises of the binary multiplicative rules are added, and the left rules act on one zone $K(\zeta; \dots)$ at any bracket depth, never across a bracket.

- Axiom: $A \Rightarrow A$, with an empty stoup.
- $/L$: from $\zeta; \Gamma \Rightarrow A$ and $K(\xi; \Delta_1, B, \Delta_2) \Rightarrow C$ infer $K(\zeta + \xi; \Delta_1, B / A, \Gamma, \Delta_2) \Rightarrow C$. $/R$: from $\zeta; \Gamma, A \Rightarrow B$ infer $\zeta; \Gamma \Rightarrow B / A$.
- $\backslash L$: from $\zeta; \Gamma \Rightarrow A$ and $K(\xi; \Delta_1, B, \Delta_2) \Rightarrow C$ infer $K(\zeta + \xi; \Delta_1, \Gamma, A \backslash B, \Delta_2) \Rightarrow C$. $\backslash R$: from $\zeta; A, \Gamma \Rightarrow B$ infer $\zeta; \Gamma \Rightarrow A \backslash B$.
- $\cdot L$: from $K(\zeta; \Delta_1, A, B, \Delta_2) \Rightarrow C$ infer $K(\zeta; \Delta_1, A \cdot B, \Delta_2) \Rightarrow C$. $\cdot R$: from $\zeta; \Gamma \Rightarrow A$ and $\xi; \Delta \Rightarrow B$ infer $\zeta + \xi; \Gamma, \Delta \Rightarrow A \cdot B$.
- $\mathbf{1}L$: from $K(\zeta; \Delta_1, \Delta_2) \Rightarrow C$ infer $K(\zeta; \Delta_1, \mathbf{1}, \Delta_2) \Rightarrow C$. $\mathbf{1}R$: $\Rightarrow \mathbf{1}$, with an empty stoup and an empty sequence.
- $\vee L$: from $K(\zeta; \Delta_1, A, \Delta_2) \Rightarrow C$ and $K(\zeta; \Delta_1, B, \Delta_2) \Rightarrow C$ infer $K(\zeta; \Delta_1, A \vee B, \Delta_2) \Rightarrow C$. $\vee R_1$, $\vee R_2$: from $z \Rightarrow A$, or from $z \Rightarrow B$, infer $z \Rightarrow A \vee B$.
- $\wedge L_1$, $\wedge L_2$: from $K(\zeta; \Delta_1, A, \Delta_2) \Rightarrow C$, or from $K(\zeta; \Delta_1, B, \Delta_2) \Rightarrow C$, infer $K(\zeta; \Delta_1, A \wedge B, \Delta_2) \Rightarrow C$. $\wedge R$: from $z \Rightarrow A$ and $z \Rightarrow B$ infer $z \Rightarrow A \wedge B$.
- $[]^{-1}L$: from $K(\zeta; \Delta_1, A, \Delta_2) \Rightarrow B$ infer $K(\zeta; \Delta_1, [[]^{-1}A], \Delta_2) \Rightarrow B$, the new bracket with an empty stoup. $[]^{-1}R$: from $[z] \Rightarrow A$, with an empty outer stoup, infer $z \Rightarrow []^{-1}A$.
- $\langle\rangle L$: from $K(\zeta; \Delta_1, [A], \Delta_2) \Rightarrow B$, the bracket with an empty stoup, infer $K(\zeta; \Delta_1, \langle\rangle A, \Delta_2) \Rightarrow B$. $\langle\rangle R$: from $z \Rightarrow A$ infer $[z] \Rightarrow \langle\rangle A$, with an empty outer stoup.
- ${!}L$: from $K(\zeta, A; \Delta_1, \Delta_2) \Rightarrow B$ infer $K(\zeta; \Delta_1, {!}A, \Delta_2) \Rightarrow B$. ${!}P$: from $K(\zeta; \Delta_1, A, \Delta_2) \Rightarrow B$ infer $K(\zeta, A; \Delta_1, \Delta_2) \Rightarrow B$.

**The two calculi.** In ${!}^{2015}_{\mathbf b}\mathbf{MALC}^{*}\mathbf{b}(\mathrm{st})$ the remaining rules are promotion, from $\zeta; \Rightarrow B$ (an empty sequence) infer $\zeta; \Rightarrow {!}B$, and contraction, for a nonempty stoup $\xi$:

$$
\frac{K(\zeta + \xi; \Delta_1, [\xi; \Gamma], \Delta_2) \Rightarrow B}{K(\zeta + \xi; \Delta_1, \Gamma, \Delta_2) \Rightarrow B} .
$$

In ${!}^{2018}_{\mathbf b}\mathbf{MALC}^{*}\mathbf{b}(\mathrm{st})$ they are promotion, from ${!}A \Rightarrow B$ (an empty stoup) infer ${!}A \Rightarrow {!}B$, and contraction, whose two new brackets have empty stoups:

$$
\frac{K(\zeta, A; \Delta_1, [A; \Gamma], \Delta_2) \Rightarrow B}{K(\zeta, A; \Delta_1, [[\Gamma]], \Delta_2) \Rightarrow B} .
$$

A sequent is derivable in a calculus when it is obtained by finitely many applications of its rules. Neither calculus has a cut rule.

## Remarks

The source's claims beyond the statement above. On cut (§4): "Unfortunately, Morrill's systems, as formulated above (Section 3), fail to enjoy cut elimination (cut admissibility)." On Morrill's full systems (§3): "Morrill's systems are quite involved, including up to 45 connectives." and "Since all Morrill's systems do not include cut as a rule, these fragments are conservative inside the bigger systems, and our undecidability results also work for the latter." On the additive-free fragments (§3): "in the absence of cut we can easily formulate fragments of ${!}^{2015}_{\mathbf b}\mathbf{MALC}^{*}\mathbf{b}(\mathrm{st})$ and ${!}^{2018}_{\mathbf b}\mathbf{MALC}^{*}\mathbf{b}(\mathrm{st})$ without additive connectives: one just removes the corresponding rules ($\vee L$, $\vee R_{1,2}$, $\wedge L_{1,2}$, $\wedge R$)." On the contraction rule of the 2018 calculus (§3): "applying contraction to ${!}N$ (actually, to $N$ located in the stoup) instantiates a secondary (parasitic) copy of ${!}N$ into an island. In order to prevent reusage of islands for parasitic extraction, the island transforms from a strong (double-bracketed) to a weak (single-bracketed) one."

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "The multiplicative-additive Lambek calculus with subexponential and bracket modalities", *Journal of Logic, Language and Information* 30:31–88, 2021, doi:10.1007/s10849-020-09320-9; read as arXiv:2008.00075v2, <https://arxiv.org/abs/2008.00075v2>: Section 3 ("Morrill's calculi with brackets and subexponential") of arXiv:2008.00075v2.
