# Kill

The expressions a node kills: every program expression at the entry, so that the entry's value
is empty; for an assignment to `X`, the expressions containing `X`; none for any other statement.
