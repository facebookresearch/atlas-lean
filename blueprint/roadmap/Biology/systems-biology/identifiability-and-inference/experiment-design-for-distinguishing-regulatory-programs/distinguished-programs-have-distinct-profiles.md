# Distinguished programs have distinct profiles

This page concerns how the distinguishability of regulatory programs by a list of experiments on a discrete logical signaling-pathway model relates to their predicted expression profiles. The question matters when a cyclic model has several steady states per experiment, so the state the cell reaches is not known in advance.

**Model.** A signaling pathway is a discrete logical model: variables take states in $\{-1, 0, 1\}$ (deactivated, neutral, activated), zero-indegree variables are *stimulators*, and every other variable's state is a fixed regulation function of its regulators' states. An *experiment* fixes the stimulator states and, optionally, the state of one non-stimulator (knockout $-1$ or over-activation $1$). A *predicted model state* of an experiment is an assignment that agrees with the experiment's fixed states (the stimulator states and the perturbed variable's state) and satisfies the regulation function of every other non-stimulator (a logical steady state): there is exactly one for an acyclic model, and possibly zero, one or several for a cyclic one. The cell is assumed to reach, under each experiment, the steady state of one of its predicted model states. A *regulatory program* is a regulator together with a regulation function giving the response of a target gene; let $R$ be a set of programs. Under a predicted model state, a program's *predicted response* is the value of its regulation function at its regulator's predicted state. For a list $E$ of experiments, a *combination of predicted model states* of $E$ chooses one predicted model state for each experiment in $E$. A program's *predicted response profile* under that combination is the vector of its predicted responses in the chosen states.

**Distinguishability.** Each predicted model state partitions $R$ by equal predicted response. Order the partitions of $R$ by refinement. The supremum of a family of partitions is the finest partition that each of them refines. The meet $\wedge$ of two partitions is their coarsest common refinement, whose blocks are the nonempty intersections of their blocks. An experiment $e$ induces the partition $T(e)$, the supremum of the partitions of its predicted model states (the single-block partition if it has none). A list $E = \{e_1, \dots, e_n\}$ induces the meet $S(E) = T(e_1) \wedge \dots \wedge T(e_n)$, and two programs are distinguished by $E$ exactly when they lie in different blocks of $S(E)$.

**Lemma.** If $E$ distinguishes two programs, their predicted response profiles differ under every combination of predicted model states of the experiments in $E$, in particular under the steady states the cell actually reaches.

## Expansion

Taking the supremum over a cyclic model's steady states counts only distinctions that hold whichever steady state is realized.

## Sources

- E. Szczurek, I. Gat-Viks, J. Tiuryn, M. Vingron, "Elucidating regulatory mechanisms downstream of a signaling pathway using informative experiments", Molecular Systems Biology 5 (2009) 287, Materials and methods, section "Distinguishing regulatory programs" (with Supplementary information S11), <https://doi.org/10.1038/msb.2009.45>, PMCID: PMC2724975.
