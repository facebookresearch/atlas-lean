# Expand a removed node

With decidable state equality and a finite enumeration at each
state, mark every matching reached entry closed, then admit all children in enumeration order.
Each child takes one legal action and adds its step cost. The supplied frontier is the one after
removal; expansion does not remove a node or test for a goal.
