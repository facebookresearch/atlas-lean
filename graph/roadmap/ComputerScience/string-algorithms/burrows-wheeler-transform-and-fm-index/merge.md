# Merge

Run until all interior bits are set or the total number of input symbols has been used
as pass fuel. Each bit still unset after a pass increments its counter. For genuine inputs
`sourceBWTs w g`, `merge_correct` proves that this fuel suffices and the output is the merged
BWT and adjacent LCPs. Other streams may return an unfinished state without a failure flag.
