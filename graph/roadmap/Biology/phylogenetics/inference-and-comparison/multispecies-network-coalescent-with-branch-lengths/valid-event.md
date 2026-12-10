# Valid Event

An event is valid among `k` active lineages when it is a split at a position below `k`, or a
merge at positions `i < j < k` whose inheritance weight lies in `[0, 1]`.
