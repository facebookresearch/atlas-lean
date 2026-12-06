# Message Passing Layer

One aggregation-based message-passing layer from node features in `F` to
node features in `H`: `aggregate` folds the multiset of neighbour features
into one message, and `combine` updates the node's own feature with it.
