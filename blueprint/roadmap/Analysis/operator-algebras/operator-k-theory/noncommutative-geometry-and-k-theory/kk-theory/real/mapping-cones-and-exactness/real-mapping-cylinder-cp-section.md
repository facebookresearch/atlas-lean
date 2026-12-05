# The real CP section of the junction quotient

For a graded real CP-semisplit extension q:B→Q of separable graded real C*-algebras with J=Kerq, put Z={f∈C([0,1],B):f(1)∈J}. The map pi:Z→C_q, pi(f)=(f(0),q composed with f), is CP-semisplit. A section is r(b,g)(0)=b and r(b,g)(t)=sqrt(h_t)b sqrt(h_t)+sqrt(I−h_t)s(g(t))sqrt(I−h_t) for t>0.

## Proof sketch

Choose the real even quasicentral h_t in J. Each time-slice is CP and has a unital contractive extension; q(h_t)=0 gives q(r_t)=g(t). As t tends to zero, quasicentrality and (I−h_t)(b−s(qb))→0 make r_t→b in norm. At time one its value is in J because g(1)=0. The same argument at every matrix level gives a graded real CP contraction into Z, and pi composed with r is identity.

## Depends on

- [The real mapping cone of a quotient](real-semisplit-mapping-cone.md)

## Proof depends on

- [Even real quasicentral ideal approximate units](../operator-and-cycle-lifting/real-quasicentral-ideal-approximation.md)
- [Forced-unit extension of a real CP contraction](../modules-and-cycle-normalization/real-cpc-unitization-extension.md)
- [Continuous functional calculus in a real C*-algebra](../../../../real/proof-foundations/hilbert-modules-and-complexification/real-continuous-functional-calculus.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998 — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Proposition21.4.1 junction algebra and quotient, p.222; the CP section supplied here verifies the semisplit restriction.
- George Skandalis, Exact sequences for the Kasparov groups of graded algebras, Canadian Journal of Mathematics 37 (1985), 193–216, DOI 10.4153/CJM-1985-013-x — [source edition](https://doi.org/10.4153/CJM-1985-013-x), Lemma1.3 semisplit Puppe hypotheses, pp.194–195.
