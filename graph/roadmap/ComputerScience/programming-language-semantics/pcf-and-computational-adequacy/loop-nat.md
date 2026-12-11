# The term $\Omega$

$\Omega$ is the closed term $\mathrm{fix}\,(\lambda x.\,x)$ of type
nat. Its call-by-value behaviour is a separate result: it steps only to itself, so
`not_cbvSteps_value_discardLoop` shows that a term containing it reaches no value.
