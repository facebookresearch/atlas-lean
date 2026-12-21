# Deferred acceptance with minority reserves

In the [school-choice model with minority reserves](school-choice-with-minority-reserves.md), the *student-proposing deferred acceptance algorithm with minority reserves* runs as follows. In step 1 every student applies to her most preferred acceptable school, if she has one. Each school $c$ first tentatively accepts, among its applicants, up to $r^m_c$ minority students of highest priority (all of them if there are fewer), then fills its remaining seats, up to capacity $q_c$, with the highest-priority applicants among the rest, and rejects the others. In step $k \ge 2$, every student rejected in step $k-1$ applies to her next acceptable choice, and each school applies the same rule to its new applicants together with the students it held after step $k-1$. The algorithm stops at the first step with no rejection, and the tentative matching becomes final; it stops after finitely many steps, since no student applies twice to the same school.

A *matching mechanism* maps each profile $(\succ_s)_{s \in S}$ of student preferences (schools' priorities, capacities and reserves held fixed) to a matching. A mechanism $\varphi$ is *strategy-proof* if no student $s$ and report $\succ'_s$ give

$$\varphi_s(\succ'_s, \succ_{S \setminus \{s\}}) \succ_s \varphi_s(\succ_S);$$

*weakly group strategy-proof* if no nonempty group $\hat S \subseteq S$ and reports $\succ'_{\hat S}$ make every member strictly better off; and *strongly group strategy-proof* if no group and reports make every member weakly and some member strictly better off.

## Depends on

- [School choice with majority quotas and minority reserves](school-choice-with-minority-reserves.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Isa E. Hafalir, M. Bumin Yenmez and Muhammed A. Yildirim, "Effective affirmative action in school choice", Theoretical Economics 8 (2013), 325–363, Sections 2 and 3. <https://doi.org/10.3982/TE1135>
- [ATLAS, `Problem.IsWeaklyGroupStrategyProof`](https://github.com/facebookresearch/atlas-lean/blob/e9c9ea5327dde14947143c09eb47aa175a7b71e7/MathlibExt/GameTheory/Matching/MinorityReserves.lean#L1016-L1026), for the nonempty-group condition. The printed definition in Hafalir et al. (Section 2, p. 332) does not state this condition.
