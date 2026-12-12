# Uniqueness of the mass-action reaction network behind an ODE system

**Networks and their ODEs.** A reaction network on species $x_1, \dots, x_n$ is a finite set of reactions $r$, each with reactant stoichiometry $a_r \in \mathbb{Z}_{\ge 0}^n$, product stoichiometry $b_r \in \mathbb{Z}_{\ge 0}^n$ and a rate law $f_r(x)$. It generates the ODE system

$$\frac{dx_s}{dt} = \sum_r (b_{r,s} - a_{r,s})\, f_r(x), \qquad s = 1, \dots, n .$$

**Conditions.**

1. (Mass action with symbolic parameters.) $f_r(x) = k_r \prod_s x_s^{a_{r,s}}$, where each $k_r$ is a symbol from a finite alphabet of parameters (not a numerical value).
2. (No void reactions.) $a_r \ne b_r$ for every $r$.
3. (Distinct parameters for equal reactants.) If $r \ne r'$ and $a_r = a_{r'}$, then $k_r \ne k_{r'}$.

Under Condition 1 the generated right-hand sides are polynomials in $x$ whose coefficients are integer linear combinations of the symbols $k_r$:

$$\frac{dx_s}{dt} = \sum_{j} c_{j,s}\, k_j \prod_{t} x_t^{a_{j,t}}, \qquad c_{j,s} \in \mathbb{Z} .$$

**Theorem.** Let the species and the parameter alphabet be finite, and give an ODE system of this form by its collected coefficients: for each pair $j = (k_j, a_j)$ of a parameter and a reactant monomial, the integer vector $c_j = (c_{j,s})_s$, where two systems are equal when all their collected coefficients agree. Call the pairs with $c_j \ne 0$ the terms of the system. Then:

1. some reaction network satisfying Conditions 1–3 generates the system if and only if $a_{j,s} + c_{j,s} \ge 0$ for every term $j$ and every species $s$;
2. in that case, the network with one reaction for each term $j$, with parameter $k_j$, reactants $a_j$ and products

    $$b_{j,s} = a_{j,s} + c_{j,s}, \qquad s = 1, \dots, n,$$

    satisfies Conditions 1–3 and generates the system;
3. every network satisfying Conditions 1–3 that generates the system is this network up to relabelling its reactions: there is a bijection from its reactions to the terms that sends each reaction with parameter $k_r$ and reactants $a_r$ to the term $(k_r, a_r)$ and preserves its products.

## Remarks

The source's claims beyond the statement above. Soliman and Heiner's Theorem 1 states uniqueness "up to basic arithmetic" (Methods). On why the conditions are needed, they write: "It is obvious that for arbitrary kinetics there is little hope to find a unique CPN. Moreover the following examples show that even quite simple kinetics can lead to ambiguity, i.e., several net structures can give the same system of ODEs (see Example 1), and that there is a need for symbolic parameters to ensure uniqueness (see Example 2)." (Methods, after Condition 1), and "Even with symbolic parameters and pure mass action kinetics, if it is allowed to use the same parameter for two distinct reactions with the same reactants, one can obtain several structures for the same ODEs." (Methods, Example 3). Their Lemma 1 reads: "Under our three conditions, all kinetics appear at least once in the ODEs." (Methods). On Michaelis–Menten terms: "Instead of polynomials, the right members of the ODEs will then be rational fractions. But thanks to the partial fraction decomposition theorem … they can be decomposed in a unique way into a sum of a polynomial and of rational fractions, with irreducible polynomials as denominator and a numerator of strictly smaller degree." (Methods, "Beyond Mass Action Law"). On structural analyses: "They do not rely on kinetic information but require a well-defined structure as stochastic analysis techniques equally do." (Abstract).

## Sources

- S. Soliman, M. Heiner, "A unique transformation from ordinary differential equations to reaction networks", PLoS ONE 5 (2010) e14284, Methods (Conditions 1–3, Lemmas 1–2, Theorem 1, Example 4, section "Beyond Mass Action Law"), <https://doi.org/10.1371/journal.pone.0014284> (PMC3008708).
