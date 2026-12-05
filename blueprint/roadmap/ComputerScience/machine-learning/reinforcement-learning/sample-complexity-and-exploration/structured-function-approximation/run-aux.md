# Run Aux

Run a strategy against a deterministic simulator with `fuel` queries left.
Fuel decrements only on queries; with no fuel left the strategy still chooses
the output action, and only a further query falls back to the default action.
