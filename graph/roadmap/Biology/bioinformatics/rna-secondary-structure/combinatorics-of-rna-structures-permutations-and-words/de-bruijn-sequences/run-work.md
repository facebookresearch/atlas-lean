# Run Work

The operation count of `EdmondsKarp.run` with the given fuel, from the given flow: it follows
the same searches, bottlenecks and augmentations, and adds `searchWork` for every round that runs a
search and `pathWork` for every augmenting path found. It counts the matrix operations of the
mathematical algorithm, not the evaluation of the implementation's flow closures.
