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

The source's claims beyond the statement above. Soliman and Heiner's Theorem 1 states uniqueness modulo elementary arithmetic (Methods). On why the conditions are needed (Methods, after Condition 1): with arbitrary kinetics, a unique CPN is plainly not much to hope for, and their examples show both that fairly simple kinetics may already be ambiguous, several net structures yielding one and the same ODE system (see Example 1), and that symbolic parameters are needed for uniqueness (see Example 2); and (Methods, Example 3) allowing one parameter to be shared by two distinct reactions with common reactants can, even under pure mass action kinetics with symbolic parameters, make several structures yield the same ODEs. Their Lemma 1 (Methods): under the three conditions, every kinetics shows up in the ODEs one or more times. On Michaelis–Menten terms (Methods, "Beyond Mass Action Law"): the right-hand sides of the ODEs are then rational fractions rather than polynomials, but by the partial fraction decomposition theorem each decomposes uniquely as a polynomial plus rational fractions whose denominators are irreducible polynomials and whose numerators have a degree strictly below the denominators'. On structural analyses (Abstract): like stochastic analysis techniques, they use no kinetic information but need a structure that is well defined.

## Sources

- S. Soliman, M. Heiner, "A unique transformation from ordinary differential equations to reaction networks", PLoS ONE 5 (2010) e14284, Methods (Conditions 1–3, Lemmas 1–2, Theorem 1, Example 4, section "Beyond Mass Action Law"), <https://doi.org/10.1371/journal.pone.0014284> (PMC3008708).
