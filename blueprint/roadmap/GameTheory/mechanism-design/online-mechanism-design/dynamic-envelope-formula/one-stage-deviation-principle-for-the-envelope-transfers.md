# One-stage-deviation principle for the envelope transfers

In a [regular Markov environment](markov-dynamic-environment.md), fix an allocation rule $\chi$ and a belief system $\Gamma \in \Gamma(\chi)$ (Conditions B(i)–B(ii) and Bayes' rule on positive-probability events), and let $\psi$ be the [transfers built from the dynamic envelope formula](payment-construction-satisfies-the-dynamic-envelope-condition.md). If no agent can gain by deviating from reporting truthfully at every history in a single period at any information set, then no agent can gain by any deviation from reporting truthfully at every history, at any information set.

## Depends on

- [Markov dynamic environment](markov-dynamic-environment.md)
- [Transfers built from the dynamic envelope formula satisfy it](payment-construction-satisfies-the-dynamic-envelope-condition.md)

## Proof depends on

None.

## Expansion

The usual one-stage-deviation principle assumes payoffs continuous at infinity, which fails here because flow payments need not be bounded. A good expansion bounds agent $i$'s continuation utility under the transfers $\psi$ using Condition U-SPR and part (ii) of the definition of a Markov environment ($\delta\phi_i < 1$ and $\|E_i\| < \infty$), shows that the expected discounted tail of any reporting strategy vanishes, and then deduces the principle from the unprofitability of one-period deviations by the standard finite-horizon induction and a limit.

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Appendix, proof of Theorem 3, Lemma A.4 and footnote 28 (pp. 622, 648); its proof is in the Supplemental Material.
