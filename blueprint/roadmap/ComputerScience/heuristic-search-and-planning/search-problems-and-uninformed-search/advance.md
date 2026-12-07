# One best-first search step

With decidable state equality, finite ordered action
enumerations, and a score in a linearly ordered type, select a minimum-score open node, ties by
first position. Return `error failure` if no node is selected and `error (success plan cost)` if
its endpoint is a goal. Otherwise remove that node and return `ok` of its expansion.
