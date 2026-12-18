# Msi Trace

A finite MSI execution for one block. Boundary `0` is initial; transaction
`j` follows `localOps j` and completes at boundary `j + 1`. `localOps length`
contains the final hits. Each hit list respects each core's program order.
Fields past their range carry no meaning.
