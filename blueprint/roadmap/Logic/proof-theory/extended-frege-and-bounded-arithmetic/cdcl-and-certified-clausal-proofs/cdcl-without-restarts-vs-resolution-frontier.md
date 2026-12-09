# CDCL without restarts versus general resolution frontier

Open frontier: whether CDCL without restarts (using standard 1-UIP asserting conflict learning and unrestricted decision orderings) p-simulates general resolution, in contrast to known exponential separations for ordered decision strategies and pool/regular resolution variants.

This frontier umbrella tracks the relative proof-complexity power of CDCL *without restarts* compared to general resolution:

1. **The main open problem:** While CDCL *with* restarts and 1-UIP learning is p-equivalent to general resolution (Pipatsrisawat–Darwiche; Atserias–Fichte–Thurley), it remains open whether nondeterministic CDCL with 1-UIP learning and *no restarts* p-simulates general resolution.
2. **Known partial results and separations:**
   - Under the ordered decision strategy (a fixed static variable ordering), non-restarting CDCL is exponentially weaker than general resolution (Mull–Pang–Razborov 2020/2022).
   - Regular resolution is exponentially weaker than pool resolution and other clause-learning proof refinements (Buss–Hoffmann–Johannsen 2008; Bonet–Buss–Johannsen 2014), whereas whether pool resolution itself p-simulates general resolution remains open.
3. **Practical decision heuristics (VSIDS):** Proof-complexity lower bounds for deterministic conflict-driven heuristics such as VSIDS (Vinyals 2020) and chronological backtracking relative to general resolution remain an active frontier.

## Expansion

Expand this frontier umbrella into settled theorems as components are added:

1. Exponential separation between non-restarting CDCL under the ordered decision strategy and general resolution (Mull–Pang–Razborov 2020, *SAT 2020*, LNCS 12178, pp. 149–165, `doi:10.1007/978-3-030-51825-7_12`; journal version *SIAM J. Comput.* 51(4):1296–1332, 2022).
2. Regular resolution, pool resolution, and resolution trees with lemmas relative to non-restarting clause learning (Buss–Hoffmann–Johannsen 2008, *LMCS* 4(4:13); Bonet–Buss–Johannsen 2014, *Journal of Artificial Intelligence Research* 49:669–703).
3. Exponential lower bounds for common variable decision heuristics including VSIDS (Vinyals 2020, *AAAI 2020*, pp. 1652–1659, `doi:10.1609/aaai.v34i02.5527`).

## Depends on

- [Polynomial equivalence of CDCL with restarts and general resolution](cdcl-with-restarts-p-equivalent-to-resolution.md)
- [Atserias–Fichte–Thurley randomized bounded-width CDCL simulation](atserias-fichte-thurley-bounded-width-cdcl.md)

## Proof depends on

- [Polynomial equivalence of CDCL with restarts and general resolution](cdcl-with-restarts-p-equivalent-to-resolution.md)

## Sources

- N. Mull, S. Pang, and A. A. Razborov, "On CDCL-based proof systems with the ordered decision strategy", in *SAT 2020*, LNCS 12178, Springer, 2020, pp. 149–165, [doi:10.1007/978-3-030-51825-7_12](https://doi.org/10.1007/978-3-030-51825-7_12), journal version *SIAM Journal on Computing* 51(4):1296–1332, 2022, [doi:10.1137/20M1362528](https://doi.org/10.1137/20M1362528) (exponential separation for ordered-decision CDCL without restarts).
- S. R. Buss, J. Hoffmann, and J. Johannsen, "Resolution trees with lemmas: resolution refinements that characterize DLL algorithms with clause learning", *Logical Methods in Computer Science* 4(4:13):1–28, 2008, [doi:10.2168/LMCS-4(4:13)2008](https://doi.org/10.2168/LMCS-4(4:13)2008) (Section 5: CDCL without restarts and pool resolution).
- M. L. Bonet, S. R. Buss, and J. Johannsen, "Improved separations of regular resolution from clause learning proof systems", *Journal of Artificial Intelligence Research* 49:669–703, 2014, [doi:10.1613/jair.4209](https://doi.org/10.1613/jair.4209) (Section 1: open problem of CDCL without restarts and pool/regular resolution).
- M. Vinyals, "Hard examples for common variable decision heuristics", in *AAAI 2020*, AAAI Press, 2020, pp. 1652–1659, [doi:10.1609/aaai.v34i02.5527](https://doi.org/10.1609/aaai.v34i02.5527) (lower bounds for VSIDS and common decision heuristics).
