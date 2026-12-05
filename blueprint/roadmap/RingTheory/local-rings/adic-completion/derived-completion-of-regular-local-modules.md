# Derived maximal-ideal completion of modules

Let $(R,\mathfrak m)$ be a complete regular Noetherian local ring. The ordinary $\mathfrak m$-adic completion of an $R$-module $N$ is $\Lambda_{\mathfrak m}N=\varprojlim_{a\ge1} N/\mathfrak m^a N$. For $s\ge0$, put $L_s N=H_s(\Lambda_{\mathfrak m}P_\bullet)$, where $P_\bullet\to N$ is a projective resolution and completion is applied termwise. Thus $L_s$ is the $s$th left derived functor of ordinary completion.

Completing the augmentation gives the canonical comparison $L_0 N\to\Lambda_{\mathfrak m}N$. The maps $P_i\to\Lambda_{\mathfrak m}P_i$ give $\eta_N:N\to L_0N$ on zeroth homology; the composite is the ordinary completion map. An $R$-module is $L_0$-complete when $\eta_N$ is an isomorphism, and the category of $L_0$-complete modules is the full subcategory on those objects. For the two-periodic coefficient ring $E_*$ with degree-zero ring $R=E_0$, the corresponding graded construction applies in each degree and respects the periodicity isomorphisms.

## Depends on

- [Regular local ring](../regular-local-rings/regular-local-ring.md)
- [Adically complete modules](adically-complete-module.md)
- [The left derived functor in a fixed degree](../../../CategoryTheory/homological-algebra/additivity-of-derived-functors/left-derived-degree-functor.md)

## Sources

- Tobias Barthel and Martin Frankland, [*Completed power operations for Morava E-theory*](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), *Algebraic & Geometric Topology* 15 (2015), 2065–2131, [DOI 10.2140/agt.2015.15.2065](https://doi.org/10.2140/agt.2015.15.2065), Appendix A.1 and Definition A.1, pp. 2117–2118.
- Mark Hovey and Neil P. Strickland, [*Morava K-theories and localisation*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), *Memoirs of the American Mathematical Society* 139 (1999), no. 666, §A.2, Theorem A.2(a), and Definition A.5, pp. 84–86.
