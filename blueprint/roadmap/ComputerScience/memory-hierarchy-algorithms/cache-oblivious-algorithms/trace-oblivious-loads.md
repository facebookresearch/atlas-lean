# Straight-line immediate and direct loads

For a fixed program consisting of loads,
`none` denotes an immediate zero and `some a` denotes a read from word `a`. Each load takes one
step. With enough budget the trace has an empty entry for each immediate load and a singleton
for each direct load, in program order; otherwise there is no completed trace.
