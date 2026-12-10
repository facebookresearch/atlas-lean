# Control Accepts

Acceptance by control alone, before the final vector test. Start at cut zero in an
initial state and finish in a final state (hence halting for a valid machine). On a nonempty
halting run the last edge reads the right marker from the left. A run with no edges remains
at cut zero: its initial state may itself be final, regardless of the word's length.
