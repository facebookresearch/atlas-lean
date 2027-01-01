# VASS languages in ordinary Petri nets

Consider a vector addition system with states (VASS) whose $k\ge 1$ counters start at zero. It reads one letter per step and accepts in a final state with all counters zero. Choose any letter $b$ of its finite alphabet. One can effectively build a labeled Petri net with unit arc weights and one final marking that accepts exactly the words of the VASS with $b$ appended. All but at most $k$ places hold at most one token each in every reachable marking. The net language is regular exactly when the VASS language is regular.

## Idea

A VASS can add more than one to a counter in a single step. A token can stand for a whole block of counter units, with the remainder recorded in finite control.

The VASS may have several final states. The extra letter gives the net one last move from any of them to a common destination. It need not be a new letter: only its position at the end matters. Requiring the exact final marking, rather than just reaching that destination, rules out leftover counter tokens.

## Statements

- [Simulating a VASS by an ordinary Petri net with one final marking](one-final-marking.md)
