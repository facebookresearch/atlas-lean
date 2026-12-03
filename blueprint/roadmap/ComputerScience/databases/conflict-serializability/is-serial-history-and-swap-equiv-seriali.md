# Serial witness

If `order` is a topological order of the precedence graph of the
labeling of `h` (for instance one computed by `TopologicalSort.sort`), then stably sorting the
labeling by the position of each transaction in `order` and erasing the identifiers gives a
serial history reachable from `h` by swaps.
