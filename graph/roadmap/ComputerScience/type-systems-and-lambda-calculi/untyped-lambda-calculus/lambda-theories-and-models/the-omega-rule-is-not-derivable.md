# Plotkin: the omega-rule is not derivable in the lambda calculus

Plotkin proved that the λβη-calculus is ω-incomplete: there are closed terms that are provably equal on every closed argument but not provably equal themselves, so the λβη-theory is not closed under the ω-rule.

**Theorem (Plotkin, 1974).** Write $\Lambda^0$ for the set of closed untyped λ-terms (λK-calculus) and $=_{\beta\eta}$ for βη-convertibility. There exist $M, N \in \Lambda^0$ such that

$$
M Z =_{\beta\eta} N Z \quad \text{for every } Z \in \Lambda^0, \qquad \text{but} \qquad M \ne_{\beta\eta} N .
$$

Consequently the λβη-theory is not closed under the ω-rule, which infers $M = N$ from $MZ = NZ$ for all $Z \in \Lambda^0$. The ω-rule also fails for the λβ-theory: there are closed $M, N$ with $MZ =_\beta NZ$ for all closed $Z$ but $M \ne_\beta N$. This does not follow from the βη statement, because βη-convertibility of each application does not imply β-convertibility; it is a separately established fact. In contrast, the rule that quantifies over all terms, including open ones, holds in λβη: taking $Z$ to be a fresh variable $x$ gives $Mx =_{\beta\eta} Nx$, hence $M =_{\beta\eta} \lambda x. Mx =_{\beta\eta} \lambda x. Nx =_{\beta\eta} N$ by η.

## Expansion

Plotkin's witnesses, the "Plotkin terms", are built from an effective enumeration of the closed terms and a fixed-point combinator. Applying either term to a closed argument $Z$ runs a recursion through the enumeration, and the recursion lets the two applications reach a common βη-reduct for every closed $Z$. This step uses that $Z$ is closed, since a free variable can never be matched against the enumeration. Non-convertibility of $M$ and $N$ follows from the Church–Rosser theorem for βη-reduction: the construction maintains a structural difference in all βη-reducts of $M$ and of $N$, so they have no common reduct. The explicit terms and this invariant are those of Plotkin's paper, presented in Barendregt's monograph, §17.3. The λβ statement is reported, together with the λβη statement, in the introduction of Intrigila and Statman's study of the strength of the ω-rule, which modifies Plotkin terms to encode quantifiers.

Key unstated prerequisites needed before this node is ready for formalization:

- The untyped λK-calculus with β- and η-reduction, the closed-term set $\Lambda^0$, and λ-theories with their closure under rules.
- The Church–Rosser theorem for βη-reduction and its use to prove non-convertibility.
- Fixed-point combinators and Kleene's enumerator of closed terms.

## Depends on

- [η-reduction and βη-conversion](../beta-reduction-and-confluence/eta-reduction-and-beta-eta-conversion.md)

## Proof depends on

- [η-reduction and βη-conversion](../beta-reduction-and-confluence/eta-reduction-and-beta-eta-conversion.md)
- [Church–Rosser theorem for βη-reduction](../beta-reduction-and-confluence/church-rosser-theorem-for-beta-eta-reduction.md)
- [Fixed point theorem for the λ-calculus](../beta-reduction-and-confluence/fixed-point-theorem-for-the-lambda-calculus.md)

## Sources

- G. D. Plotkin, "The λ-calculus is ω-incomplete", *Journal of Symbolic Logic* 39(2) (1974), 313–317, [https://doi.org/10.2307/2272645](https://doi.org/10.2307/2272645) (main theorem, for closed terms in λK-βη).
- B. Intrigila and R. Statman, "The omega rule is $\Pi^1_1$-complete in the λβ-calculus", *Logical Methods in Computer Science* 5(2:6) (2009), [https://doi.org/10.2168/LMCS-5%282%3A6%292009](https://doi.org/10.2168/LMCS-5%282%3A6%292009) (Introduction: the ω-rule fails in λβ and in λβη; §3 recalls the Plotkin terms).
