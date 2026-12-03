# Loss form of a policy

The policy `lossPolicy π` plays on a loss table: it reads each
observed loss `ℓ` in its history as the reward `1 - ℓ`, and chooses its next arm with the law that
`π` gives at the resulting history of arms and rewards.
