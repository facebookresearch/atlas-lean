# Operation Costs

Nonnegative operation charges for the simple work-list algorithm: `bottomInit i`
charges setting node `i` to bottom, `emptyTest` charges a work-list emptiness test,
and `add i` and `remove i` charge adding and removing node `i`. `constraint i x`
charges evaluation, comparison and assignment together at node `i` and valuation `x`;
`enumerate i` charges dependency retrieval and enumeration together.
This structure imposes no uniform bound over nodes or valuations; numerical upper bounds
are hypotheses of `running_time`. Dependency-set construction is excluded.
