# Blair's order on many-to-many pre-matchings

In a [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md), for an agent $a$ and sets $A, D$ of possible partners of $a$, write $A \succeq^B_a D$ if $A = D$ or $A = \mathrm{Ch}(A \cup D, P(a))$, and $A \succ^B_a D$ if moreover $A \ne D$. So $a$ would keep exactly $A$ if $D$ were also available.

For [pre-matchings](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/pre-matching.md) $\nu, \nu'$, put $\nu' \le_B \nu$ if every firm has $\nu(f) \succeq^B_f \nu'(f)$ and every worker has $\nu'(w) \succeq^B_w \nu(w)$. So moving up in $\le_B$ makes every firm weakly better off and every worker weakly worse off, in this order. The order $\le_{B,W}$ with the roles of firms and workers exchanged is the reverse of $\le_B$.

A set $A$ is *choice-closed* for $a$ if $\mathrm{Ch}(A, P(a)) = A$. A pre-matching is *choice-closed* if every agent's set is choice-closed for that agent.

## Depends on

- [Many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md)
- [Choice of a partner set](../../many-to-many-stability/many-to-many-matching/definitions/choice.md)
- [Many-to-many pre-matchings](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/pre-matching.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 4.4, the relation $R^B$, and Section 9.2, Definition 9.2. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>
