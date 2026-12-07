# The fuel suffices

For decidable tokens `T` and variables `V`, every list of constraints
`cs` and every `k`, the worklist is empty after the first `k` constraints of `cs` are processed
with fuel `fuel cs`: every call of `propagate` in the run of `solve cs` ends with an empty
worklist.
