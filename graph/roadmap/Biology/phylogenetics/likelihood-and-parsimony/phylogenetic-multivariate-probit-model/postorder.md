# Postorder

Stores at tip i the message with variance 0 and mean X i, and at an unlabelled node with branch
lengths (t, s) the message `combine t s` of its children's messages; it counts 6 + 4P operations and
one visit per unlabelled node, and one visit per tip.
