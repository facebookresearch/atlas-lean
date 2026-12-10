# Balanced Factor Penalty

For a real scale `ε`, the balanced factor penalty of real matrices `W` (`n × K`) and `α`
(`K × J`) is `ε / 2 * (‖W‖_F² / n + ‖α‖_F² / J)`, where `n` and `J` are the numbers of cells and
genes and `‖·‖_F²` is the sum of squared entries (`rowsSq _ none`): the factor penalty with weight
`ε / n` on `W` and `ε / J` on `α`.
