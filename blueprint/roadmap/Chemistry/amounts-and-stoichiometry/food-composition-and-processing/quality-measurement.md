# Reading a food composition specification

A moisture specification, a balance prediction and a preference ranking answer different questions. An instrument can report how much water a portion appears to contain. A decision rule says what to do with that reading. A panel can rank samples without measuring how far apart the preferences are.

**Definition (simple acceptance of a moisture reading).** Suppose the specification gives an inclusive interval $[T_L,T_U]$ for wet-basis moisture, with $0\le T_L\le T_U\le 100$ in percent. Under the agreed rule, accept the measured item exactly when its reported value $y$, in the same units and on the same basis, satisfies $T_L\le y\le T_U$. The endpoints count. This is a decision about a measurement, not a guarantee that the unknown true value is in the interval. In practice, the uncertainty must be suitable for the intended decision; a rule with a guard band uses different acceptance limits.

## Expansion

Statement prerequisites:

- [Wet-basis moisture content](../moisture-content-on-wet-and-dry-bases/wet-basis.md)
- [Sample mean](../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/sample-mean.md)

## Sources

- Joint Committee for Guides in Metrology, [JCGM 106:2012](https://www.bipm.org/utils/common/documents/jcgm/JCGM_106_2012_E.pdf), §3.3.5, Note 1 (inclusion of tolerance limits), and §8.2.1–8.2.3, “Decision rule based on simple acceptance”; compare §8.3 for guard bands.
- NIST, [Technical Note 1297, Appendix A](https://www.nist.gov/pml/nist-technical-note-1297/nist-tn-1297-appendix-law-propagation-uncertainty), §A.4, equations (A-4)–(A-5), for the replicate mean and its Type A standard uncertainty; §A.1 for additional sources of variability.
- ISO, [ISO 8587:2006, Sensory analysis: Methodology: Ranking](https://www.iso.org/standard/36172.html), public abstract, paragraphs 1–3: ranking records order, including order of preference, but not degree of difference.
