# Termination-insensitive noninterference for programs with output

In a labelled
transition system with at most one outgoing label–successor pair at each configuration,
a command `c` satisfies this property if, for every initial low memory `low`, finite output
prefix `trace` (possibly empty), and output `o`, whenever `trace ++ [o]` is possible from some
initial high memory, its knowledge set equals the union of the knowledge sets of all
`trace ++ [o']`, over outputs `o'`. These are unmarked observations: the trace need not be
maximal, and nothing is required of the knowledge gained by observing $\Uparrow$. See Askarov,
Hunt, Sabelfeld and Sands (2008), §2, Definitions 2–3 and 5.
