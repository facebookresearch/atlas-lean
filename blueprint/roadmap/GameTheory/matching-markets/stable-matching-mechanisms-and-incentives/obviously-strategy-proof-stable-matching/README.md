# Obviously strategy-proof stable matching

A mechanism is obviously strategy-proof when, at every question it asks a participant, the worst outcome from answering truthfully is at least as good as the best outcome from any other answer. This is stronger than strategy-proofness of the rule it implements, and it depends on how the questions are ordered.

## Idea

When the women's priorities are aligned enough, the men-optimal stable matching can be reached by questions of the form "is this woman your favorite among those left?", each of which is safe to answer truthfully. This works for identical priorities, through serial dictatorship, and more generally for acyclical priorities. It fails when three women rank three men in rotated orders ($a \succ b \succ c$, $b \succ c \succ a$, $c \succ a \succ b$): then no mechanism implementing any stable rule is obviously strategy-proof, because a man must answer before he can see what the others' answers will leave him.

## Statements

- [Extensive-form matching mechanisms and obvious strategy-proofness](extensive-form-matching-mechanisms-and-obvious-strategy-proofness.md)
- [Acyclical priority profiles](acyclical-priority-profiles.md)
- [Serial dictatorship obviously implements stable matching when women agree](serial-dictatorship-obviously-implements-stable-matching-when-women-agree.md)
- [With acyclical priorities the men-optimal stable matching is obviously strategy-proof](with-acyclical-priorities-the-men-optimal-stable-matching-is-obviously-strategy-proof.md)
- [An obviously strategy-proof stable mechanism can exist under cyclical priorities](an-obviously-strategy-proof-stable-mechanism-can-exist-under-cyclical-priorities.md)
- [An obviously strategy-proof mechanism implements a strategy-proof rule](an-obviously-strategy-proof-mechanism-implements-a-strategy-proof-rule.md)
- [A stable rule that is strategy-proof for men is men-optimal](a-stable-rule-that-is-strategy-proof-for-men-is-men-optimal.md)
- [No stable matching rule is obviously strategy-proof for some cyclical priority profiles](no-stable-matching-rule-is-obviously-strategy-proof-under-cyclic-priorities.md)

## Related topics

- [Stable matching mechanisms and incentives](../README.md): strategy-proofness of the men-optimal stable mechanism.
- [Rural hospitals theorem](../../rural-hospitals-theorem/README.md): every stable matching matches the same agents, which pins down the strategy-proof stable rule.
- [Gale–Shapley algorithm](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/gale-shapley-algorithm/README.md): deferred acceptance, which computes the men-optimal stable matching.

## Sources

- Itai Ashlagi and Yannai A. Gonczarowski, "Stable matching mechanisms are not obviously strategy-proof", Journal of Economic Theory (2018), as numbered in the authors' arXiv version (v5), Sections 2–4. <https://doi.org/10.1016/j.jet.2018.07.001>
