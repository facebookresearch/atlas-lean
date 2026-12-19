# Slice card

For finite state and tracked-column types $S$ and $K$, the cell index set of one sweep slice
(one forward column and one per tracked parameter) has $(|K| + 1)\,|S|$ elements. This counts table
entries, not runtime allocations. Source: Churbanov and Winters-Hilt (2008), Methods, forward sweep,
which bounds the memory of the transition-count recurrence by $O(NQ)$.
