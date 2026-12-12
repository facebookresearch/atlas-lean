# Notions of semantic preservation

Compare the behavior sets of programs in two
possibly different languages over common observations. Equality and the two inclusions compare
all behaviors. Safe backward inclusion assumes the *entire source* avoids `wrong`; safe forward
inclusion transports each *individual source behavior* outside `wrong`. Preservation of a given
wrong-excluding specification transports satisfaction of that set, and preservation of safety
transports satisfaction of the complement of `wrong`.
