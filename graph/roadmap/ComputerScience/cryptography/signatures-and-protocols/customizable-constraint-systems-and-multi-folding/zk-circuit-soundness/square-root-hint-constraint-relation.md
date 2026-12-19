# Constraint relation for a square-root hint followed by scaling

**Definition (Chaliasos et al., Section 3.1(i), Figure 2).** Let $p$ be prime and write $c$ for the circuit's multiplier in $\mathbb{F}_p$. For a private input $x$, a claimed public output $y$, and an auxiliary wire value $h$, all in $\mathbb{F}_p$, define the constraint relation by

$$
R_c(x,y,h) \iff h^2=x \;\land\; y=ch.
$$

The square-root hint supplies a candidate for $h$ during witness generation. The circuit emits the two equalities above as constraints; the hint itself is not a constraint (Section 3.1(ii), “Witness Generation”).

## Depends on

- [Relational semantics of an arithmetic constraint system](arithmetic-constraint-system-semantics.md)

## Sources

- S. Chaliasos, J. Ernstberger, D. Theodore, D. Wong, M. Jahanara, and B. Livshits, “SoK: What Don't We Know? Understanding Security Vulnerabilities in SNARKs,” *33rd USENIX Security Symposium*, 2024, Section 3.1(i), Figure 2 (p. 3857), and Section 3.1(ii), “Witness Generation” (p. 3858) ([paper](https://www.usenix.org/system/files/usenixsecurity24-chaliasos.pdf)).
