# Is FTL

`a` follows the leader: in every round it plays a minimizer of the cumulative loss of the
rounds already observed. The predicate only constrains which actions are played; it does not
say how a tie is broken, so a tie may be broken using information that is not yet observed
(the explicit rule `ftlTwo` breaks ties in a fixed way).
