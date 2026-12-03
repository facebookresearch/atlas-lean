# Rank index for planar range reporting

An index consists of a planar kd-tree `tree`,
an array of coordinate pairs `byX`, and a coordinate array `byY`, with no constraints on the
three fields. In an index built by `preprocess`, the tree stores pairs of even coordinate
ranks, `byX` holds the original points in x order, and `byY` holds their y coordinates in
y order.
