# Force Collapse Index Traced empty failure regression

The selector's out-of-loop failure arm is observable on a concrete empty
stack and agrees with `forceCollapseIndex? = none`; the collapse loop itself
short-circuits before calling this arm.
