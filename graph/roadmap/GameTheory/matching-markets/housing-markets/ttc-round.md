# Round of an agent

The round, counted from `0`, in which agent `i` leaves: the infimum
of the set `{k | i ∉ M.ttcRemaining (k + 1)}`. An infimum of naturals is `0` when the set is
empty, but every agent leaves (`ttcRemaining_natCard`), so this set is nonempty and the
infimum is its least element.
